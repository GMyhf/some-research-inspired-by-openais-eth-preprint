import Paper7.FinitePrecisionPhysicalWords
import Paper7.FinitePrecisionTaylorHeight

/-! Exact signed rational words for the two kinds of physical scalar
constant used by the actual marked scan, including the zero-order
projection and the positive-order part of the shifted difference. -/

namespace Paper7.PhysicalWord
open WordSimulation BinaryPanel PhysicalChart Polynomial MainLayout
open scoped BigOperators Polynomial

def readWord {B:ℕ} (w:Fin B→Bool) : ℤ :=(bitWord w).toInt

theorem exactWord (h:ℕ) (z:ℤ) (hz:|z|≤(2:ℤ)^h) : readWord (enc (h+2) z)=z := by
  unfold readWord enc
  rw [bitWord_bits]
  have u:=abs_le.mp hz
  have p:0<(2:ℤ)^h:=by positivity
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals
    rw [show h+2-1=h+1 by omega,pow_succ]
    omega

theorem denominator_height (Q k:ℕ) (hk:k≤Q) :
    |((k.factorial*Q.factorial:ℕ):ℤ)|≤(2:ℤ)^shiftedBits Q := by
  let b:=Nat.clog 2 (Q+1)
  have h:Q≤2^b:=(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have fact (j:ℕ) (hj:j≤Q) : j.factorial≤2^(b*Q):=by
    rw [pow_mul]
    exact (Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left (hj.trans h) _).trans
      (Nat.pow_le_pow_right (by positivity) hj))
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have exp:b*Q+b*Q≤shiftedBits Q:=by
    change b*Q+b*Q≤(3+b)*(4*Q+3)+(1+b)*Q
    nlinarith
  exact_mod_cast (show k.factorial*Q.factorial≤2^(shiftedBits Q) from
    (Nat.mul_le_mul (fact k hk) (fact Q le_rfl)).trans
    (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) exp))

variable {Q D J:ℕ} [NeZero Q] {A V I F K:Type} [LinearOrder A] [Fintype A]
variable [Fintype V] [DecidableEq V] {target:I→V} {owner:I→F}
variable (e:Label (Fin Q) A≃Fin D) (P:Packing (Fin Q) A V I F K target owner)

def decoded (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:Fin J) : ℤ×ℤ :=
  let B:=shiftedBits Q+2
  let out:=(pair e P B t lo k i v j).run (IntegerCircuit.words B (fun _=>0))
  (readWord (fun l=>out (.inl l)),readWord (fun l=>out (.inr l)))

theorem decode_pair (t:ℤ) (ht:|t|≤(Q:ℤ)) (lo k:ℕ) (hk:lo+k≤Q) (i:I) (v:V) (j:Fin J) :
    decoded e P t lo k i v j=((taylor t (intPhysical P lo k i v)).coeff j.val,
      ((k.factorial*Q.factorial:ℕ):ℤ)) := by
  simp only [decoded,pair_run,Sum.elim_inl,Sum.elim_inr]
  exact congrArg₂ Prod.mk (exactWord _ _ (physical_height P t ht lo k hk i v _))
      (exactWord _ _ (denominator_height _ _ (by omega)))

theorem fraction (t:ℤ) (ht:|t|≤(Q:ℤ)) (lo k:ℕ) (hk:lo+k≤Q) (i:I) (v:V) (j:Fin J) :
    let w:=decoded e P t lo k i v j
    0<w.2 ∧ (w.1:ℚ)/(w.2:ℚ)=(taylor (t:ℚ) (P.physicalRow (alternator lo k) node i v)).coeff j.val := by
  rw [decode_pair e P t ht lo k hk]
  refine ⟨by dsimp;positivity,?_⟩
  change _/((((k.factorial*Q.factorial:ℕ):ℤ):ℚ))=_
  rw [Int.cast_natCast,div_eq_iff (by positivity)]
  exact (rational P t lo k i v j.val).trans (mul_comm ..)

theorem row_literals (t:ℤ) (ht:|t|≤(Q:ℤ)) (lo k:ℕ) (hk:lo+k≤Q) (i:I) (v:V) (j:Fin (J+1)) :
    let w:=decoded e P t lo k i v j
    let a:=P.physicalRow (alternator lo k) node i v
    (C (a.eval (t:ℚ))).coeff j.val=(if j.val=0 then (w.1:ℚ)/(w.2:ℚ) else 0) ∧
    ((taylor (t:ℚ) a).divX*X).coeff j.val=(if j.val=0 then 0 else (w.1:ℚ)/(w.2:ℚ)) := by
  dsimp only
  rw [(fraction e P t ht lo k hk i v j).2]
  cases h:j.val with
  | zero=>simp
  | succ z=>simp [coeff_mul_X,coeff_divX]

#print axioms fraction
#print axioms row_literals
end Paper7.PhysicalWord
