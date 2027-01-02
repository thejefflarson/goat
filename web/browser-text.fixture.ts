// Browsers refuse text encoding and decoding over shared memory, and node allows it
// (Chrome 159, checked 2026-12-24). Importing this makes node refuse it too.

function refuseShared(of: string, view: unknown): void {
  if (ArrayBuffer.isView(view) && (view.buffer as unknown) instanceof SharedArrayBuffer) {
    throw new TypeError(`Failed to execute '${of}': the provided value must not be shared.`);
  }
}

const { encodeInto } = TextEncoder.prototype;
TextEncoder.prototype.encodeInto = function (text, into) {
  refuseShared("encodeInto", into);
  return encodeInto.call(this, text, into);
};

const { decode } = TextDecoder.prototype;
TextDecoder.prototype.decode = function (bytes, options) {
  refuseShared("decode", bytes);
  return decode.call(this, bytes, options);
};
