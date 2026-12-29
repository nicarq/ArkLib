set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cells=${1:?Pass the number of physical cells and paths to L3 inputs}
shift
test "$cells" = 3312 || test "$cells" = 5904
test "$#" -gt 0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
clang++ -Wall -Wextra -Werror -DACCELERATE_NEW_LAPACK -O3 -std=c++20 -framework Accelerate "$here/prebits4.cpp" -o "$work/matrix"
clang++ -Wall -Wextra -Werror -O3 -std=c++20 "$here/moment4.cpp" -o "$work/moment"
for file in "$@"; do
  path=$(cd "$(dirname "$file")" && pwd)
  label=$(basename "$path")
  (
    cd "$work"
    ./matrix "$path/$(basename "$file")" "$cells"
    printf '%s ' "$label"
    ./moment
  )
done
