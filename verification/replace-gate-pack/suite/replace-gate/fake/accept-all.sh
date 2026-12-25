while [ $# -gt 1 ]; do [ "$1" = --fn ] && fn=$2; shift; done
echo "ACCEPTED $fn anything"
