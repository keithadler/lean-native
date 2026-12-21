import LeanNative.Driver.Main

namespace LeanNative.Tests.CliArg

open LeanNative.Driver

#guard findFlagVal ["--opt=-O2", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--lto=thin", "-o", "/tmp/bin"] "--lto" "off" == "thin"
#guard findFlagVal ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin"] "--lto" "off" == "thin"
#guard findFlagVal ["--opt", "-O2", "-o", "/tmp/bin"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["foo.lean", "--opt=-O2"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt-extra=foo", "-o", "bin"] "--opt" "-O3" == "-O3"
#guard findFlagVal ["--opt-extra", "foo", "-o", "bin"] "--opt" "-O3" == "-O3"

#guard positionalInput? ["--opt=-O2", "--lto=thin", "-o", "/tmp/bin", "foo.lean"] == some "foo.lean"
#guard findFlagVal ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] "--out-dir" ".lean-native-opt" == "/tmp/alloc"
#guard findFlagVal ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] "--runs" "11" == "7"
#guard positionalInput? ["--out-dir=/tmp/alloc", "--runs=7", "foo.lean"] == some "foo.lean"

#guard findFlagVal ["--opt=-O2", "--opt", "-O0"] "--opt" "-O3" == "-O2"
#guard findFlagVal ["--opt", "-O0", "--opt=-O2"] "--opt" "-O3" == "-O0"
#guard findFlagVal ["--opt"] "--opt" "-O3" == "-O3"
#guard findFlagVal [] "--opt" "-O3" == "-O3"
#guard findFlagVal ["--opt="] "--opt" "-O3" == ""
#guard findFlagVal ["-o=/tmp/bin", "foo.lean"] "-o" "a.out" == "/tmp/bin"
#guard findFlagVal ["--from-olean=Foo.Bar"] "--from-olean" "" == "Foo.Bar"
#guard parseFromOleanArg? ["--from-olean=Foo.Bar"] == some (`Foo.Bar)
#guard parseFromOleanArg? ["--from-olean", "Foo.Bar"] == some (`Foo.Bar)
#guard (parseFromOleanArg? ["foo.lean"]).isNone

end LeanNative.Tests.CliArg
