// SIGILL (ill.cc). Plain types only: tests/ill.cc includes this beside a C library's headers.
#pragma once
extern unsigned int ill_miss;                  // what the processor lacks, of the instructions ill.cc knows
void ill_setup(unsigned long hwcap);           // looks at AT_HWCAP; takes SIGILL only where something is missing
void install_sigill();
