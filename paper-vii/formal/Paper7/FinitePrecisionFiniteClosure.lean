import Paper7.FinitePrecisionWordFlag
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Finite.Card

/-! An actual polynomially bounded additive-pivot algorithm for ordinary
coordinatewise algebra closure in finite word tables. -/

namespace Paper7.BinaryElimination

variable {R:Type*} [CommRing R]

def products (v:List R) := v.flatMap (fun x=>v.map (x*·))

theorem products_mem (v:List R) (z:R) : z∈products v ↔ ∃x∈v,∃y∈v,x*y=z := by
  simp [products]

theorem products_length (v:List R) : (products v).length=v.length*v.length := by
  simp [products,List.length_flatMap]

def ringGenerated (v:List R) := Subring.closure {x|x∈v}

theorem multiply_generators (v:List R) (h:∀x∈v,∀y∈v,x*y∈generated v) :
    ∀x∈generated v,∀y∈generated v,x*y∈generated v := by
  let M:=generated v
  have h1 (x:R) (hx:x∈v) : M≤M.comap (AddMonoidHom.mulLeft x) :=
    (generated_le v _).mpr (h x hx)
  intro x hx y hy
  have h2 : M≤M.comap (AddMonoidHom.mulRight y) := (generated_le v _).mpr (fun z hz=>h1 z hz hy)
  exact h2 hx

def expand (t:Flag R ⊤ ⊥) (v:List R) := t.compact (v++products v)

theorem expand_mono (t:Flag R ⊤ ⊥) (v:List R) : generated v≤generated (expand t v) := by
  rw [expand,t.compact_correct,Flag.generated_append];exact le_sup_left

theorem expand_closed (t:Flag R ⊤ ⊥) (v:List R) (A:Subring R) (hv:generated v≤A.toAddSubgroup) :
    generated (expand t v)≤A.toAddSubgroup := by
  rw [expand,t.compact_correct,Flag.generated_append]
  apply sup_le hv
  apply (generated_le _ _).mpr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩:=(products_mem v z).mp hz
  exact A.mul_mem (hv (in_generated hx)) (hv (in_generated hy))

theorem stable_contains (t:Flag R ⊤ ⊥) (inputs v:List R) (h1:(1:R)∈generated v)
    (hi:∀x∈inputs,x∈generated v) (hs:generated (expand t v)≤generated v) :
    (ringGenerated inputs).toAddSubgroup≤generated v := by
  have hp : generated (products v)≤generated v := by
    rw [expand,t.compact_correct,Flag.generated_append] at hs;exact le_trans le_sup_right hs
  have hm:=multiply_generators v (fun x hx y hy=>hp (in_generated ((products_mem v _).mpr ⟨x,hx,y,hy,rfl⟩)))
  let A:Subring R:={generated v with one_mem':=h1,mul_mem':=fun {x y} hx hy=>hm x hx y hy}
  exact (show ringGenerated inputs≤A from Subring.closure_le.mpr (fun x hx=>hi x hx))

def closureRound (t:Flag R ⊤ ⊥) (inputs:List R) : ℕ→List R
  | 0=>t.compact (1::inputs)
  | k+1=>expand t (closureRound t inputs k)

theorem round_lower (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ) :
    generated (1::inputs)≤generated (closureRound t inputs k) := by
  induction k with
  | zero=>rw [closureRound,t.compact_correct]
  | succ k ih=>exact ih.trans (expand_mono t _)

theorem round_upper (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ) :
    generated (closureRound t inputs k)≤(ringGenerated inputs).toAddSubgroup := by
  induction k with
  | zero=>
    rw [closureRound,t.compact_correct]
    apply (generated_le _ _).mpr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (ringGenerated inputs).one_mem
    · exact Subring.subset_closure hx
  | succ k ih=>exact expand_closed t _ _ ih

theorem round_strict (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ)
    (hne:generated (closureRound t inputs k)≠(ringGenerated inputs).toAddSubgroup) :
    generated (closureRound t inputs k)<generated (closureRound t inputs (k+1)) := by
  refine lt_of_le_of_ne (expand_mono t _) (fun h=>hne (le_antisymm (round_upper t inputs k) ?_))
  exact stable_contains t inputs _ (round_lower t inputs k (in_generated List.mem_cons_self))
    (fun x hx=>round_lower t inputs k (in_generated (List.mem_cons_of_mem _ hx))) h.ge

theorem strict_card {G:Type*} [AddCommGroup G] [Finite G] {A B:AddSubgroup G} (h:A<B) :
    Nat.card A<Nat.card B := by
  classical
  letI:=Fintype.ofFinite A
  letI:=Fintype.ofFinite B
  obtain ⟨z,hz,hz'⟩:=SetLike.exists_of_lt h
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_of_notMem
    (A.inclusion h.le) (AddSubgroup.inclusion_injective _) (b:=(⟨z,hz⟩:B))
    (by rintro ⟨x,e⟩
        have ex : (x:G)=z := congrArg Subtype.val e
        exact hz' (ex ▸ x.property))

theorem double_card {G:Type*} [AddCommGroup G] [Finite G] {A B:AddSubgroup G} (h:A<B) :
    2*Nat.card A≤Nat.card B := by
  have hlt:=strict_card h
  obtain ⟨q,hq⟩:=AddSubgroup.card_dvd_of_le h.le
  have hq2 : 2≤q := by
    by_contra! e
    have hle:=Nat.mul_le_mul_left (Nat.card A) (show q≤1 by omega)
    rw [←hq,mul_one] at hle;omega
  calc
    _=Nat.card A*2:=Nat.mul_comm _ _
    _≤Nat.card A*q:=Nat.mul_le_mul_left _ hq2
    _=_:=hq.symm

theorem round_growth [Finite R] (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ)
    (hne:generated (closureRound t inputs k)≠(ringGenerated inputs).toAddSubgroup) :
    2^k≤Nat.card (generated (closureRound t inputs k)) := by
  induction k with
  | zero=>exact Finite.card_pos
  | succ k ih=>
    have hp:generated (closureRound t inputs k)≠(ringGenerated inputs).toAddSubgroup := by
      intro e
      exact hne (le_antisymm (round_upper t inputs _) (e ▸ expand_mono t (closureRound t inputs k)))
    have hstep:=double_card (round_strict t inputs k hp)
    rw [pow_succ];nlinarith [ih hp]

theorem closure_correct [Finite R] (t:Flag R ⊤ ⊥) (hc:Nat.card R≤2^t.depth) (inputs:List R) :
    generated (closureRound t inputs t.depth)=(ringGenerated inputs).toAddSubgroup := by
  by_contra h
  have hbig:=round_growth t inputs t.depth h
  have hsmall:=strict_card (lt_of_le_of_ne (round_upper t inputs _) h)
  have hcard:=Nat.card_le_card_of_injective (f:=Subtype.val (p:=fun x:R=>x∈(ringGenerated inputs).toAddSubgroup))
    Subtype.val_injective
  omega

theorem round_length (t:Flag R ⊤ ⊥) (inputs:List R) (k:ℕ) : (closureRound t inputs k).length=t.depth := by
  cases k <;> apply t.compact_length

theorem table_card (n w:ℕ) : Nat.card (Table n w)=2^(n*w) := by
  simp only [Table,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,Nat.mul_comm w]

def tableClosure (n w:ℕ) (inputs:List (Table n w)) :=
  closureRound (fullTableFlag n w) inputs (n*w)

theorem tableClosure_correct (n w:ℕ) (inputs:List (Table n w)) :
    generated (tableClosure n w inputs)=(ringGenerated inputs).toAddSubgroup := by
  rw [tableClosure,←fullTableFlag_depth]
  exact closure_correct _ (by rw [table_card,fullTableFlag_depth]) inputs

#print axioms tableClosure_correct
#print axioms round_growth

end Paper7.BinaryElimination
