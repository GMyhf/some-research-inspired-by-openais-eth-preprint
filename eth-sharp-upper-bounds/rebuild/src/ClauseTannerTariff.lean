import ClauseTannerUniversal
import Paper7.NativeDfsMeasuredIteration
import CanonicalRagged

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy

theorem rank_request_length (rw cw limit : Nat) (body : Word)
    (score : Nat→Nat) (top j : Nat) :
    (render rw cw limit body score top j).request.length=4*rw+body.length+2 := by
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    SharpUpper.Canonical.pair_length a b
  unfold Bank.request render
  rw [plen,plen,size,size]
  omega

/-- Quantitative rate reduction for the actual nested ranked machine: the
fixed state bytes do not grow with numeric rank, and each measured point
price and radius are charged separately. This is a tariff lemma, not an
assumption about how the points are computed. -/
theorem ranked_tariff (rw cw limit : Nat) (body : Word) (score : Nat→Nat)
    (top C e B S : Nat) (T W : Nat→Nat)
    (clock : ∀j<limit,T j≤B) (space : ∀j<limit,W j≤S) :
    let states := fun j=>(render rw cw limit body score top j).encode
    let ℓ := 6*rw+2*cw+body.length+4
    let prep := fun j=>C*((false::states j).length+2+1)^e
    spent states (fun j=>prep j+T j) limit≤
      limit*(116*(ℓ+1)+28*(C*(ℓ+4)^e+B)) ∧
    spaceAt states (fun j=>prep j+W j) limit≤
      116*(ℓ+1)+16*(C*(ℓ+4)^e+S) := by
  intro states ℓ prep
  have len (j : Nat) : (states j).length=ℓ := render_length _ _ _ _ _ _ _
  have p (j : Nat) : prep j=C*(ℓ+4)^e := by
    change C*(((false::states j).length+2+1)^e)=_
    rw [List.length_cons,len]
  constructor
  · apply spent_le
    · intro j _; exact (len j).le
    · intro j hj; rw [p]; exact Nat.add_le_add_left (clock j hj) _
  · apply space_le
    · intro j _; exact (len j).le
    · intro j hj; rw [p]; exact Nat.add_le_add_left (space j hj) _

#print axioms rank_request_length
#print axioms ranked_tariff
end SharpETH.GeneralSender.ClauseBank


