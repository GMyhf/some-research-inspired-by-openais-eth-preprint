import Paper7.WilliamsIKWGeneratorInput
import Paper7.WilliamsIKWExtract

noncomputable section
namespace Paper7.WilliamsIKW.Generator
open NativeDfsControl.Files FiniteThreshold NW Fiber
open scoped BigOperators
namespace Setting
variable (p:WilliamsHierarchy.Program) (A k:ℕ) (S:Shape) (h:Setting)
def row (budget:Budget p A k S h) (r:Round S h.u.length) (j:Fin (width p A h)):Fin h.s:=
  ⟨Design.rowN h.s k (r.castLE budget.rounds).val j.val,Nat.mod_lt _ h.prime_s.pos⟩
theorem rows_thin (budget:Budget p A k S h) (i j:Round S h.u.length) (early:j.val < i.val):
    (NW.common (row p A k S h budget i) (row p A k S h budget j)).card≤k:=by
  letI:Fact h.s.Prime:=⟨h.prime_s⟩
  let a:=i.castLE budget.rounds;let b:=j.castLE budget.rounds
  have ne:a≠b:=by intro eq_;have:=congrArg Fin.val eq_;change i.val=j.val at this;omega
  have one (v:Round S h.u.length) (l:Fin (width p A h)):(row p A k S h budget v l).val=
      (Design.row h.s k (v.castLE budget.rounds) l).val:=(Design.row_value ..).symm
  have translate (l:Fin (width p A h)):(row p A k S h budget i l=row p A k S h budget j l)↔
      Design.row h.s k a l=Design.row h.s k b l:=by
    rw [Fin.ext_iff,one,one];constructor
    · intro e;exact (fin_injective h.s) (Fin.ext e)
    · intro e;exact congrArg ZMod.val e
  have eq_:NW.common (row p A k S h budget i) (row p A k S h budget j)=
      Finset.univ.filter (fun l:Fin (width p A h)=>Design.row h.s k a l=Design.row h.s k b l):=by
    ext l;simp only [common,Finset.mem_filter,Finset.mem_univ,true_and,translate]
  rw [eq_];exact Design.overlaps h.s k _ budget.size a b ne
def index (budget:Budget p A k S h) (r:Round S h.u.length) (j:Fin (width p A h)):Fin (width p A h*h.s):=
  finProdFinEquiv (j,row p A k S h budget r j)
def words (i:Fin (seeds p A h)) (a:Fin (width p A h*h.s)):ℕ:=(i.val/h.Q^a.val)%h.Q
def symbol (budget:Budget p A k S h) (i:Fin (seeds p A h)) (r:Round S h.u.length) (j:Fin (width p A h)):ℕ:=
  words p A h i (index p A k S h budget r j)
def sampleSeed :Fin (seeds p A h)≃(Fin (width p A h)→Fin h.s→ZMod h.Q):=by
  letI:NeZero h.Q:=⟨h.prime_Q.ne_zero⟩
  exact (FieldTape.grid h.Q (width p A h*h.s)).trans
    (((finProdFinEquiv.symm:Fin (width p A h*h.s)≃Fin (width p A h)×Fin h.s).arrowCongr (Equiv.refl _)).trans
    (Equiv.curry _ _ _))
theorem symbol_value (budget:Budget p A k S h) (i:Fin (seeds p A h)) (r:Round S h.u.length) (j:Fin (width p A h)):
    symbol p A k S h budget i r j=((sampleSeed p A h i) j (row p A k S h budget r j)).val:=by
  letI:NeZero h.Q:=⟨h.prime_Q.ne_zero⟩
  exact (FieldTape.grid_value h.Q (width p A h*h.s) i (index p A k S h budget r j)).symm
end Setting
end Paper7.WilliamsIKW.Generator
#print axioms Paper7.WilliamsIKW.Generator.Setting.rows_thin
#print axioms Paper7.WilliamsIKW.Generator.Setting.symbol_value
