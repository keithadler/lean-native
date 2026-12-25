"""Assemble a listing with clang and print its words (test data only). usage: asm_words.py file.s"""
import struct, subprocess, sys
subprocess.run(['clang', '--target=aarch64-linux-gnu', '-march=armv9-a+sve2', '-c', sys.argv[1], '-o', '/tmp/w.o'], check=True)
b = open('/tmp/w.o', 'rb').read(); off, = struct.unpack_from('<Q', b, 0x28); es, n, si = struct.unpack_from('<HHH', b, 0x3a)
sh = [struct.unpack_from('<IIQQQQIIQQ', b, off + i * es) for i in range(n)]; st = b[sh[si][4]:]
t = next(b[s[4]:s[4] + s[5]] for s in sh if st[s[0]:st.index(b'\0', s[0])] == b'.text')
print(', '.join('0x%08x#32' % w for w, in struct.iter_unpack('<I', t)))
