import Paper7.QuantumDoubledPolynomial
import Paper7.QuantumTensorHeight

/-! Bound every entry of the actual doubled integer tables. Conjugation
preserves height; the unmeasured quiet-line factor costs just its two
original local products, independently of the size of the Hilbert space. -/
noncomputable section
namespace Paper7.QuantumDoubledPolynomial
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal QuantumDoubled QuantumPolynomial
open scoped Classical
theorem unfinished (gs:List (Gate n)) (r k:ℕ) (F:Form n) (old:Limited F k):Limited (prepare gs r F).2 (k+gs.length):=by
  induction gs generalizing r k F with
  | nil=>exact old
  | cons g gs ih=>
    cases g with
    | single i g=>
      have h:=ih r (k+1) (QuantumNetwork.push F i g) (QuantumPolynomial.pushed g i old)
      simpa only [prepare,List.length_cons,show k+1+gs.length=k+(gs.length+1) by omega] using h
    | double i j ne g=>
      have h:=ih (r+1) k (reset F r i j) (QuantumPolynomial.cleared i j r k old)
      intro u a b;exact (h u a b).trans (Nat.pow_le_pow_right (by decide) (by rw [List.length_cons];omega))
def localHeight (gs:List (Gate n)):=2*(gs.length+1)+1
theorem entries_small (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (j:Fin (Fintype.card (V gs x z J)))
    (s:Fin (Fintype.card (Edge gs J))→Bool) (c:Fin 4):
    ((entries gs x z J j s) c).natAbs≤2^(localHeight gs):=by
  let a:=gs.length+1;let K:=2^a
  have pos:1≤K:=Nat.two_pow_pos _
  have larger:K≤2^(localHeight gs):=Nat.pow_le_pow_right (by decide) (show a≤2*(gs.length+1)+1 by dsimp only [a];omega)
  have paircap:K*K+K*K=2^(localHeight gs):=by
    dsimp only [K,a,localHeight];rw [Nat.two_mul,pow_succ,pow_add];ring
  have start_:Limited (QuantumNetwork.start x) 0:=fun _ b c=>identity_height b c
  have fin_:Limited (prepared gs x).2 (0+gs.length):=unfinished gs 0 0 (QuantumNetwork.start x) start_
  have mat (i:Fin n) (a b:Bool):height ((prepared gs x).2.mat i a b)≤K:=
    (fin_ i a b).trans (Nat.pow_le_pow_right (by decide) (by change 0+gs.length≤gs.length+1;omega))
  have from_ (p:Tensor) (mem:p∈list_ gs x z) (σ:ℕ→Bool):height (tensor p σ)≤K:=
    (compiled_height gs 0 0 (QuantumNetwork.start x) z start_ σ _ mem).trans (by simp [K,a])
  have half_ (b:Bool) (p:Tensor) (mem:p∈list_ gs x z) (σ:ℕ→Bool):height (halfValue b p σ)≤K:=by
    cases b <;>cases p <;>first | exact from_ _ mem σ | exact pos
  have orient_ (b:Bool) (u:Word):height (oriented b u)=height u:=by cases b <;>simp [oriented,QuantumBounds.conj_]
  let σ:=s∘(Fintype.equivFin (Edge gs J))
  have ends (i:Fin n) (b:Bool):height (endWord gs x z J i b σ)≤2^(localHeight gs):=by
    unfold endWord;split
    · rw [orient_];exact (mat ..).trans larger
    · split
      · rw [orient_];exact (mat ..).trans larger
      · cases b with
        | true=>exact pos.trans larger
        | false=>
          let t:=(prepared gs x).2.mat i
          have sq (b:Bool):height (squared (t b (x i)))≤K*K:=by
            unfold squared;exact (height_mul ..).trans (Nat.mul_le_mul (mat ..) ((QuantumBounds.conj_ _).trans_le (mat ..)))
          exact (height_add ..).trans ((Nat.add_le_add (sq false) (sq true)).trans_eq paircap)
  have all_ (u:V gs x z J):height (localWord gs x z J σ u)≤2^(localHeight gs):=by
    rcases u with (⟨i,b⟩|i)|⟨j,b⟩
    · change height (oriented b _)≤_;rw [orient_];exact (half_ true _ (List.getElem_mem i.isLt) _).trans larger
    · change height (if _ then one else zero)≤_;split <;>first | exact pos.trans larger | exact Nat.zero_le _
    · change height (rightWord gs x z J (j,b) σ)≤_
      cases splitAt:split_ gs x z j with
      | inl r=>
        simp only [rightWord,splitAt,orient_]
        have mem:((prepared gs x).1[r.val])∈list_ gs x z:=by rw [←earlier_tensor gs x z r];exact List.getElem_mem _
        exact (half_ false _ mem _).trans larger
      | inr i=>simpa only [rightWord,splitAt] using ends i b
  have coord (w:Word):((coords w) c).natAbs≤height w:=by fin_cases c <;>simp [coords,height] <;>omega
  exact (coord _).trans (all_ _)
#print axioms entries_small
end Paper7.QuantumDoubledPolynomial
end
