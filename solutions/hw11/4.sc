// #Sireum #Logika

import org.sireum._

//isSorted returns whether nums is sorted in ascending order
//isSorted(1,3,4,4,6) -> true
//isSorted(1,3,4,3,6) -> false

def isSorted(nums: ZS): B = {
  Contract(
    Requires(nums.size > 1),
    Ensures(
      Res[B] == T __>: (∀(0 until nums.size-1)(k => (nums(k) <= nums(k+1)))),
      Res[B] == F __>: (∃(0 until nums.size-1)(k => (nums(k) > nums(k+1))))
    )
  )
  var sorted: B = true
  var i: Z = 0
  while (i < nums.size-1) {
    Invariant(
      Modifies(i, sorted),
      0 <= i,
      i <= nums.size-1,
      sorted == T __>: (∀(0 until i)(k => (nums(k) <= nums(k+1)))),
      sorted == F __>: (∃(0 until i)(k => (nums(k) > nums(k+1))))
    )

    if (nums(i) > nums(i+1)) {
      sorted = false
    }
    i = i + 1
  }

  return sorted
}

///////// Test code ///////////
var test: ZS = ZS(1,3,4,4,6)
var sort: B = isSorted(test)
assert(sort == true)

test = ZS(1,3,4,3,6)
sort = isSorted(test)
assert(sort == false)

test = ZS(2,3)
sort = isSorted(test)
assert(sort == true)