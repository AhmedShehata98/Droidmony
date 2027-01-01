#!/bin/sh
# ill.sh: SIGILL's emulation (runtime/ill.cc) on the computer, with QEMU: a processor with LSE and pointer authentication, whose own answers check the test, and an ARMv8.0 one
# without them, where the runtime has to give the same ones. Needs clang, lld, python3, aarch64-linux-gnu-g++, qemu-aarch64. Leaves build/tests/ill, which also runs on a phone:
#   adb push build/tests/ill /data/local/tmp/ && adb shell /data/local/tmp/ill
#   and under the runtime, with the guest's own handlers:  adb push build/msh /data/local/tmp/illt/msh && adb push build/tests/ill /data/local/tmp/illt/root/ill
#   adb shell 'cd /data/local/tmp/illt && mkdir -p run && chmod 755 msh root/ill && ./msh $PWD/root /ill ill guest signals'
set -e; cd "$(dirname "$0")/.."; T=build/tests; mkdir -p $T/o
sh runtime/build.sh > /dev/null
clang++ -target aarch64-linux-gnu -ffreestanding -fno-stack-protector -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-pic -fno-asynchronous-unwind-tables -mgeneral-regs-only -mno-outline-atomics -O2 -std=c++20 -Wall -Wno-parentheses -c runtime/ill.cc -o $T/o/ill.o
${CXX_AARCH64:-aarch64-linux-gnu-g++} -static -march=armv8-a -O1 -std=c++20 -Wall -Wno-parentheses -pthread tests/ill.cc $T/o/ill.o -o $T/ill
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; mkdir -p $W/root $W/run; cp $T/ill $W/root/ill
for cpu in max cortex-a72; do
  echo "== $cpu"; qemu-aarch64 -cpu $cpu $T/ill
  rm -f $W/run/rt.log; qemu-aarch64 -cpu $cpu build/msh +$W/root /ill ill guest   # "+": without seccomp, which QEMU has not
  [ ! -f $W/run/rt.log ] || grep 'msh: ' $W/run/rt.log || true
done
grep -q 'msh: ill LSE done' $W/run/rt.log || { echo "the runtime did not take SIGILL"; exit 1; }
echo "ill: ok"
