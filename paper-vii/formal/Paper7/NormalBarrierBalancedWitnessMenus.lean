import Paper7.NormalBarrierBalancedWitnessThickness

/-! The bounded-size permutation-circuit menu in NB2b. Inputs and the
two free Boolean constants can feed any gate or output. A gate is an
arbitrary fan-in-two truth table with two pointed older wires; outputs
may point to any input, constant, or gate. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessMenus
open QuadraticVerifier Minimax SharedCircuit WitnessSampling WitnessThickness
open scoped BigOperators Classical

abbrev Wire (w n : ℕ) := (Fin w ⊕ Bool) ⊕ Fin n
abbrev Row (w n : ℕ) := (Bool→Bool→Bool) × Wire w n × Wire w n
abbrev Rows (w n : ℕ) := (i : Fin n) → Row w i.val
abbrev Raw (w n : ℕ) := Rows w n × (Fin w → Wire w n)
abbrev Bounded (w b : ℕ) := Σ n : Fin (b+1), Raw w n.val

def build : (n : ℕ) → Rows w n → Program (Row w) n
  | 0, _ => .empty
  | n+1, rows => .push (build n (fun i => rows i.castSucc)) (rows (Fin.last n))

def wire (x : Word w) (old : Fin n → Bool) : Wire w n → Bool :=
  Sum.elim (Sum.elim x id) old

def operation (x : Word w) (g : Row w n) (old : Fin n → Bool) : Bool :=
  g.1 (wire x old g.2.1) (wire x old g.2.2)

def eval (s : Bounded w b) (x : Word w) : Word w :=
  fun i => wire x ((build s.1.val s.2.1).run (operation x)) (s.2.2 i)

abbrev Menu (w b : ℕ) := {s : Bounded w b // Function.Bijective (eval s)}

def perm (s : Menu w b) : Equiv.Perm (Finset (Fin w)) :=
  (setWord w).trans ((Equiv.ofBijective (eval s.val) s.property).trans (setWord w).symm)

def identity (w b : ℕ) : Menu w b :=
  ⟨⟨0,fun i => Fin.elim0 i,fun i => .inl (.inl i)⟩,Function.bijective_id⟩

theorem wire_count (w n : ℕ) : Fintype.card (Wire w n)=w+2+n := by simp [Wire]
theorem row_count (w n : ℕ) : Fintype.card (Row w n)=16*(w+2+n)^2 := by
  simp only [Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,wire_count]
  ring

def codeCount (w b : ℕ) := (b+1)*((16*(w+2+b)^2)^b*(w+2+b)^w)

theorem menu_count (w b : ℕ) : Fintype.card (Menu w b) ≤ codeCount w b := by
  apply (Fintype.card_subtype_le _).trans
  change Fintype.card (Σ n : Fin (b+1), Rows w n.val × (Fin w → Wire w n.val))≤_
  rw [Fintype.card_sigma]
  have one (i : Fin (b+1)) :
      Fintype.card (Rows w i.val × (Fin w→Wire w i.val)) ≤
        (16*(w+2+b)^2)^b*(w+2+b)^w := by
    have hi : i.val≤b := Nat.lt_succ_iff.mp i.isLt
    have base : 0<16*(w+2+b)^2 := by positivity
    have prod : Fintype.card (Rows w i.val) ≤ (16*(w+2+b)^2)^i.val := by
      rw [show Fintype.card (Rows w i.val) = ∏ j : Fin i.val, Fintype.card (Row w j.val) from Fintype.card_pi]
      apply (Finset.prod_le_prod' (fun j (_ : j∈Finset.univ) => show Fintype.card (Row w j.val) ≤ 16*(w+2+b)^2 by
        rw [row_count]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))).trans_eq
      simp
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,wire_count]
    exact Nat.mul_le_mul (prod.trans (Nat.pow_le_pow_right base hi)) (Nat.pow_le_pow_left (by omega) _)
  apply (Finset.sum_le_sum (fun i _ => one i)).trans_eq
  simp [codeCount]

def bits (w b : ℕ) := Nat.clog 2 (w+2+b)
def exponent (w b : ℕ) := bits w b +(4+2*bits w b)*b + bits w b*w

theorem code_bits (w b : ℕ) : codeCount w b ≤ 2^exponent w b := by
  let L := bits w b
  have cap : w+2+b ≤ 2^L := Nat.le_pow_clog (by decide) _
  have first : b+1≤2^L := (by omega : b+1≤w+2+b).trans cap
  have gate : 16*(w+2+b)^2≤(2:ℕ)^(4+2*L) := by
    rw [pow_add,pow_mul']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)
  have last : (w+2+b)^w≤2^(L*w) := by rw [pow_mul]; exact Nat.pow_le_pow_left cap _
  have power : (16*(w+2+b)^2)^b ≤ 2^((4+2*L)*b) := by rw [pow_mul]; exact Nat.pow_le_pow_left gate _
  change (b+1)*(_*_)≤2^(L+(4+2*L)*b+L*w)
  calc
    _ ≤ 2^L*(2^((4+2*L)*b)*2^(L*w)) := Nat.mul_le_mul first (Nat.mul_le_mul power last)
    _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

theorem menu_lists (w b : ℕ) (A : Finset (Fin w))
    (room : (2:ℝ)^exponent w b * Real.exp (-(2:ℝ)^(Aᶜ.card)/32) < 1/2) :
    ∃ W : Finset (Finset (Fin w)), W.Nonempty ∧ W.card≤2^(Aᶜ.card) ∧
      (circuit W).length≤2^(Aᶜ.card)*(4*w+4)+1 ∧
      ∀ (t : Menu w b) (a : ℕ) (c : WitnessPins.Coeff (Fin w ⊕ Fin a)),
        (∀ z, (∃ y : Finset (Fin a), anf c (z.disjSum y)≠0) ↔ (perm t).symm z∈W) →
        2^((A.card+1)/2)≤(supportOf c).card ∧ ∃ M∈supportOf c, A.card≤M.toLeft.card := by
  have cnt : (Fintype.card (Menu w b):ℝ) ≤ (2:ℝ)^exponent w b := by exact_mod_cast (menu_count w b).trans (code_bits w b)
  obtain ⟨W,len,all⟩ := one_list (T:=Menu w b) A perm (fun _ => unitCoeff w) 0 (by decide)
    (fun _ => unit_degree w) (fun _ => ⟨∅,by rw [unit_eval]; decide⟩)
    ((mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le).trans_lt room)
  obtain ⟨j,_,s,hs,_,_,yes⟩ := all (identity w b)
  refine ⟨W,⟨_,(yes s hs).mpr rfl⟩,len,(list_cost W).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _),?_⟩
  intro t a c rel
  obtain ⟨j,hj,s,hs,_,zeros,one⟩ := all t
  obtain ⟨lo,M,hm,d⟩ := plain_chart A j s hj hs (by simpa using zeros) c (fun k hk => (rel (j∪k)).trans (one k hk))
  exact ⟨lo,M,hm,Finset.card_le_card d⟩

end Paper7.NormalBarrier.WitnessMenus

#print axioms Paper7.NormalBarrier.WitnessMenus.code_bits
#print axioms Paper7.NormalBarrier.WitnessMenus.menu_lists
