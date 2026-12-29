import XCTest

@testable import GoatKit

final class DocumentOffsetsTests: XCTestCase {
    private func units(_ text: String) -> [UInt16] { Array(text.utf16) }

    func testUTF8LengthCountsBytesNotUnits() {
        let text = units("aé€😀")
        XCTAssertEqual(DocumentOffsets.utf8Length(text), 1 + 2 + 3 + 4)
        XCTAssertEqual(DocumentOffsets.utf8Length(text, end: 3, start: 1), 2 + 3)
        XCTAssertEqual(DocumentOffsets.utf8Length([0xD800]), 3, "a lone surrogate is written as U+FFFD")
    }

    func testAnEndPastTheTextIsClamped() {
        XCTAssertEqual(DocumentOffsets.utf8Length(units("ab"), end: 9), 2)
    }

    func testUnitsAtMovesAPositionInsideACharacterToItsEnd() {
        let text = units("aé😀b")
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 0), 0)
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 1), 1)
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 2), 2, "inside the é")
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 4), 4, "inside the emoji, which is two units")
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 7), 4)
        XCTAssertEqual(DocumentOffsets.unitsAt(text, bytes: 99), 5, "past the end is the end")
    }

    func testEditBetweenKeepsTheSharedEnds() {
        XCTAssertEqual(DocumentOffsets.editBetween(units("abcdef"), units("abXYef")), UnitEdit(from: 2, to: 4, length: 2))
        XCTAssertEqual(DocumentOffsets.editBetween(units("abc"), units("abc")), UnitEdit(from: 3, to: 3, length: 0))
        XCTAssertEqual(DocumentOffsets.editBetween(units("aaa"), units("aaaa")), UnitEdit(from: 3, to: 3, length: 1))
        XCTAssertEqual(DocumentOffsets.editBetween(units(""), units("hi")), UnitEdit(from: 0, to: 0, length: 2))
    }

    func testWholeWidensAnEditThatCutsASurrogatePair() {
        let before = units("a😀b")
        let cut = UnitEdit(from: 2, to: 2, length: 1)
        XCTAssertEqual(DocumentOffsets.whole(cut, in: before), UnitEdit(from: 1, to: 3, length: 3))
        XCTAssertEqual(DocumentOffsets.whole(UnitEdit(from: 1, to: 3, length: 0), in: before), UnitEdit(from: 1, to: 3, length: 0))
    }
}

final class DocumentMessageTests: XCTestCase {
    func testADocDecodesWithItsTicketAndChords() {
        let json = """
            {"type":"doc","ticket":7,"rev":3,"text":"hé","anchor":1,"head":3,"can_undo":true,"can_redo":false,
             "binds":[{"chord":"Mod-z","label":"Undo"}]}
            """
        XCTAssertEqual(
            DocumentMessage.decode(json),
            .doc(
                ticket: 7,
                doc: RawDoc(rev: 3, text: "hé", anchor: 1, head: 3, canUndo: true, canRedo: false),
                binds: [RawBind(chord: "Mod-z", label: "Undo")]))
    }

    func testReadyAndFailedDecode() {
        XCTAssertEqual(DocumentMessage.decode(#"{"type":"ready"}"#), .ready)
        XCTAssertEqual(DocumentMessage.decode(#"{"type":"failed","message":"boom"}"#), .failed("boom"))
    }

    func testAnythingElseDecodesToNil() {
        XCTAssertNil(DocumentMessage.decode(#"{"type":"nope"}"#))
        XCTAssertNil(DocumentMessage.decode(#"{"type":"doc","ticket":1}"#))
        XCTAssertNil(DocumentMessage.decode("not json"))
        XCTAssertNil(DocumentMessage.decode(String(repeating: " ", count: DocumentMessage.maxBodyBytes + 1)))
    }
}

final class BindingEchoTests: XCTestCase {
    func testATextTheViewHasTypedPastIsAnEchoNotAnEdit() {
        var echo = BindingEcho("a")
        echo.record("ab")
        echo.record("abc")
        XCTAssertFalse(echo.isExternal("a", viewText: "abc"), "the binding is two keystrokes behind")
        XCTAssertFalse(echo.isExternal("ab", viewText: "abc"))
        XCTAssertFalse(echo.isExternal("abc", viewText: "abc"))
    }

    func testTheBindingMayBeAnyNumberOfKeystrokesBehind() {
        let typed = (1...40).map { String(repeating: "a", count: $0) }
        var echo = BindingEcho("")
        for text in typed { echo.record(text) }
        for text in [typed[0], typed[0], typed[20], typed[39]] {
            XCTAssertFalse(echo.isExternal(text, viewText: typed[39]), "\(text.count) typed")
        }
    }

    func testAnEarlierTextIsAnEditOnceTheBindingHasPassedIt() {
        var echo = BindingEcho("a")
        echo.record("ab")
        XCTAssertFalse(echo.isExternal("ab", viewText: "ab"))
        XCTAssertTrue(echo.isExternal("a", viewText: "ab"), "the file was reverted")
    }

    func testATextNobodyTypedCameFromOutside() {
        var echo = BindingEcho("a")
        XCTAssertTrue(echo.isExternal("new", viewText: "a"))
        XCTAssertFalse(echo.isExternal("new", viewText: "new"), "and is now the view's own")
    }
}
