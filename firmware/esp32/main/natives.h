#pragma once

/* Registers the host functions a goat program imports: the `goat` runtime
   imports every module may have, and the `gpio`, `timer` and `serial`
   foreign functions the recording host in wamr/tests/blink.rs declares. */
int goat_register_natives(void);
