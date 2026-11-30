import Paper7.WilliamsIKWProtocolGrid
import Paper7.WilliamsIKWProtocolCircuit

/-! Bit bounds for the true C1 integer polynomial, its honest partial
Boolean sums, and the interpolation of any bounded purported grid. The
bound on forged answers covers negative values and signed cancellation. -/
namespace Paper7.WilliamsIKW.SumCheck.Precision
open DefinitionalCNF CircuitEncoding Finset
def Fits (z : ℤ) (b : ℕ) := z.natAbs≤2^b
theorem Fits.more {z : ℤ} {a b : ℕ} (h : Fits z a) (le : a≤b) : Fits z b :=
  h.trans (Nat.pow_le_pow_right Nat.zero_lt_two le)
theorem one_ (b : ℕ) : Fits 1 b := Nat.one_le_pow _ _ (by decide)
theorem zero_ (b : ℕ) : Fits 0 b := Nat.zero_le _
theorem prod_ {x y : ℤ} {a b : ℕ} (left : Fits x a) (right : Fits y b) : Fits (x*y) (a+b) := by
  unfold Fits; rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul left right
theorem add_ {x y : ℤ} {a : ℕ} (left : Fits x a) (right : Fits y a) : Fits (x+y) (a+1) := by
  unfold Fits; rw [pow_succ]; exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add left right).trans_eq (by omega))
theorem sub_ {x y : ℤ} {a : ℕ} (left : Fits x a) (right : Fits y a) : Fits (x-y) (a+1) := by
  unfold Fits; rw [pow_succ]; exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add left right).trans_eq (by omega))
theorem ofNat_ (z : ℕ) : Fits (z:ℤ) z := Nat.lt_two_pow_self.le
theorem bit_ (b : Bool) (h : ℕ) : Fits (bit b) h := by cases b; exact zero_ _; exact one_ _
theorem at_ (xs : List ℤ) (h : ℕ) (all_ : ∀v∈xs,Fits v h) (i : ℕ) : Fits (xs[i]?.getD 0) h := by
  cases eq_ : xs[i]? with
  | none => exact zero_ _
  | some n => exact all_ n (List.mem_of_getElem? eq_)

theorem lit {I : Type} (idx : I→ℕ) (l : Literal I) (v : List ℤ) (h : ℕ) (all_ : ∀a∈v,Fits a h) :
    Fits ((neg (literal idx l)).at_ v) (h+2) := by
  obtain ⟨i,b⟩ := l
  have x := at_ v h all_ (idx i)
  cases b
  · exact sub_ (one_ _) (sub_ (one_ _) x)
  · exact (sub_ (one_ _) x).more (Nat.le_succ _)
theorem clause {I : Type} (idx : I→ℕ) (c : Clause I) (v : List ℤ) (h : ℕ) (all_ : ∀a∈v,Fits a h) :
    Fits ((falsifier idx c).at_ v) (c.length*(h+2)) := by
  induction c with
  | nil => exact one_ _
  | cons l c ih =>
    have val_ := prod_ (lit idx l v h all_) ih
    simpa only [falsifier, Expr.at_, List.length_cons, Nat.succ_mul, Nat.add_comm (h+2)] using val_
theorem cnf {I : Type} (idx : I→ℕ) (F : CNF I) (v : List ℤ) (h : ℕ) (all_ : ∀a∈v,Fits a h)
    (three : ∀c∈F,c.length≤3) : Fits ((clauses_ idx F).at_ v) (F.length*(3*(h+2)+1)) := by
  induction F with
  | nil => exact one_ _
  | cons c F ih =>
    have lim := (clause idx c v h all_).more (Nat.mul_le_mul_right (h+2) (three c (List.mem_cons_self ..)))
    have rest := ih (fun C hc => three C (List.mem_cons_of_mem _ hc))
    have val_ := prod_ (sub_ (one_ _) lim) rest
    apply val_.more
    rw [List.length_cons]; exact le_of_eq (by ring)
def score (g h : ℕ) := (4*g+1)*(3*(h+2)+1)
theorem source (c : Circuit (Fin w)) (xs : List ℤ) (h : ℕ) (small : ∀a∈xs,Fits a h) :
    Fits ((sourceExpr c).at_ xs) (score c.gates h) :=
  (cnf _ _ xs h small (CircuitEncoding.formula_size c).2.2).more
    (Nat.mul_le_mul_right _ (CircuitEncoding.formula_size c).2.1)
theorem summed (k h : ℕ) (f : List Bool → ℤ) (small : ∀bs, Fits (f bs) h) : Fits (cube k f) (h+k) := by
  induction k generalizing f with
  | zero => exact small []
  | succ k ih => exact add_ (ih _ (fun bs=>small (false::bs))) (ih _ (fun bs=>small (true::bs)))
theorem reading (c : Circuit (Fin w)) (d k h : ℕ) (pre : List ℤ) (j : Grid.Node d)
    (small : ∀a∈pre,Fits a h) (node : d≤h) :
    Fits (Grid.readings d (sourceExpr c) k pre j) (score c.gates h+k) := by
  apply summed; intro bs; apply source
  intro a ha; rcases List.mem_append.mp ha with before|after
  · rcases List.mem_append.mp before with in_|single
    · exact small a in_
    · have eq_ := List.mem_singleton.mp single
      exact eq_ ▸ (ofNat_ j.val).more ((Nat.le_of_lt_succ j.isLt).trans node)
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp after; exact bit_ _ _

theorem product {I : Type} [DecidableEq I] (S : Finset I) (f : I→ℤ) (a : ℕ)
    (small : ∀i∈S,Fits (f i) a) : Fits (∏i∈S,f i) (S.card*a) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.card_empty,Nat.zero_mul]; exact one_ _
  | @insert i S fresh ih =>
    rw [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh,Nat.succ_mul,Nat.add_comm (S.card*a)]
    exact prod_ (small i (mem_insert_self ..)) (ih (fun j hj=>small j (mem_insert_of_mem hj)))
theorem sum {I : Type} [DecidableEq I] (S : Finset I) (f : I→ℤ) (a : ℕ)
    (small : ∀i∈S,Fits (f i) a) : Fits (∑i∈S,f i) (a+S.card) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty,Nat.add_zero]; exact zero_ _
  | @insert i S fresh ih =>
    rw [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh]
    exact add_ ((small i (mem_insert_self ..)).more (Nat.le_add_right ..)) (ih (fun j hj=>small j (mem_insert_of_mem hj)))

theorem kernel (j : Grid.Node d) (z : ℤ) (h : ℕ) (small : Fits z h) (nodes : d≤h) :
    Fits (Grid.kernel j z) (d*(h+1)) := by
  have bound (i : Grid.Node d) : Fits (z-Grid.point i) (h+1) :=
    sub_ small ((ofNat_ i.val).more ((Nat.le_of_lt_succ i.isLt).trans nodes))
  simpa only [Grid.kernel,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel] using product (univ.erase j) _ (h+1) (fun i _=>bound i)
theorem denominator (i : Grid.Node d) : Fits (Grid.denominator i) (d*(d+1)) :=
  kernel i (Grid.point i) d ((ofNat_ i.val).more (Nat.le_of_lt_succ i.isLt)) le_rfl
theorem weight (i : Grid.Node d) : Fits (Grid.weight i) (d*(d*(d+1))) := by
  simpa only [Grid.weight,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel] using product (univ.erase i) _ _ (fun j _=>denominator j)
theorem scale (d : ℕ) : Fits (Grid.scale d) ((d+1)*(d*(d+1))) := by
  simpa only [Grid.scale,Finset.card_univ,Fintype.card_fin] using product (Finset.univ : Finset (Grid.Node d)) _ _ (fun j _=>denominator j)
def evalBits (d h m : ℕ) := m+d*(d*(d+1))+d*(h+1)+(d+1)
theorem value (v : Grid.Node d→ℤ) (z : ℤ) (m h : ℕ) (all_ : ∀j,Fits (v j) m) (small : Fits z h) (nodes : d≤h) :
    Fits (Grid.value v z) (evalBits d h m) := by
  simpa only [Grid.value,evalBits,Finset.card_univ,Fintype.card_fin] using
    sum (Finset.univ : Finset (Grid.Node d)) _ _ (fun j _=>prod_ (prod_ (all_ j) (weight j)) (kernel j z h small nodes))
end Paper7.WilliamsIKW.SumCheck.Precision
#print axioms Paper7.WilliamsIKW.SumCheck.Precision.reading
#print axioms Paper7.WilliamsIKW.SumCheck.Precision.value
