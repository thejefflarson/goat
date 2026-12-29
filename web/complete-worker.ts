import { type ToCompleter, answering } from "./completer.ts";

const answer = answering((found) => self.postMessage(found));
self.onmessage = ({ data }: MessageEvent<ToCompleter>) => answer(data);
