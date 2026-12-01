import CanonicalCountWord
import CountWordFixture24

namespace SharpETH.Crosswalk

/-- Both ABI specifications use the very same bits of the same natural. -/
theorem count_word_eq (n : Nat) :
    SharpETH.Output.countWord n =
      OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.countWord n := rfl

#print axioms count_word_eq
end SharpETH.Crosswalk