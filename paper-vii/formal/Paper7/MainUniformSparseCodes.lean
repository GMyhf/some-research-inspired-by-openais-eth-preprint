import Paper7.MainUniformSparseWalk
import Paper7.MainUniformTupleWords

/-! Rank all width-k clauses by k digits in base 2n+1. Distinct ranks
can denote the same clause. The least representative gives one live row
per clause and leaves the empty clause present when required. -/
noncomputable section
namespace Paper7.MainUniform.SparseCodes
open MainSparse
def names (n:ℕ):Lit (Fin n)≃Fin (n*2):=(Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
def capacity (n k:ℕ):ℕ:=(n*2+1)^k
abbrev Code (n k:ℕ):=Fin (capacity n k)
def digit {n k:ℕ} (c:Code n k) (j:Fin k):Fin (n*2+1):=finFunctionFinEquiv.symm c j
def clause {n k:ℕ} (c:Code n k):Cl (Fin n):=Finset.univ.filter (fun l=>∃j,digit c j=(names n l).castSucc)
@[simp] theorem mem {n k:ℕ} (c:Code n k) (l:Lit (Fin n)):l∈clause c↔∃j,digit c j=(names n l).castSucc:=by simp [clause]
theorem narrow {n k:ℕ} (c:Code n k):(clause c).card≤k:=by
  let place:=fun a:clause c=>(mem c a.val).mp a.property
  let f:=fun a:clause c=>(place a).choose
  have equal (a:clause c):digit c (f a)=(names n a.val).castSucc:=(place a).choose_spec
  have inj:Function.Injective f:=by
    intro a b eq_;apply Subtype.ext;apply (names n).injective;apply Fin.ext
    exact congrArg (fun i:Fin (n*2+1)=>i.val) ((equal a).symm.trans ((congrArg (digit c) eq_).trans (equal b)))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem cover {n k:ℕ} (C:Cl (Fin n)) (width:C.card≤k):∃i:Code n k,clause i=C:=by
  let L:=C.toList
  let d:=fun j:Fin k=>if h:j.val<L.length then (names n L[j.val]).castSucc else Fin.last (n*2)
  let i:Code n k:=finFunctionFinEquiv d
  have eq_ (j:Fin k):digit i j=d j:=congrFun (finFunctionFinEquiv.symm_apply_apply d) j
  refine ⟨i,?_⟩;ext l;rw [mem];constructor
  · rintro ⟨j,h⟩;rw [eq_] at h
    by_cases live:j.val<L.length
    · simp only [d,dif_pos live] at h
      have e:= (names n).injective (Fin.ext (congrArg (fun i:Fin (n*2+1)=>i.val) h))
      exact e ▸ Finset.mem_toList.mp (List.getElem_mem ..)
    · simp only [d,dif_neg live] at h
      have e:=congrArg Fin.val h;have lt_:=(names n l).isLt
      change n*2=(names n l).val at e;omega
  · intro hc;obtain ⟨j,h,e⟩:=List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    have bound:j<k:=h.trans_le ((Finset.length_toList C).le.trans width)
    refine ⟨⟨j,bound⟩,?_⟩;rw [eq_];simp only [d,dif_pos h,e,L]

def first {n k:ℕ} (i:Code n k):Prop:=∀j:Code n k,j.val < i.val→clause j≠clause i
theorem unique {n k:ℕ} {i j:Code n k} (a:first i) (b:first j) (e:clause i=clause j):i=j:=by
  rcases Nat.lt_trichotomy i.val j.val with lt_|eq_|gt
  · exact False.elim (b i lt_ e)
  · exact Fin.ext eq_
  · exact False.elim (a j gt e.symm)
theorem representative {n k:ℕ} (C:Cl (Fin n)) (h:C.card≤k):∃i:Code n k,first i∧clause i=C:=by
  classical
  let S:=Finset.univ.filter (fun i:Code n k=>clause i=C)
  obtain ⟨j,hj⟩:=cover C h
  have live:S.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i:=S.min' live
  have hi:clause i=C:=(Finset.mem_filter.mp (Finset.min'_mem _ live)).2
  refine ⟨i,fun j lt_ eq_=>?_,hi⟩
  have hj:j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq_.trans hi⟩
  have le:i≤j:=Finset.min'_le S j hj
  exact (Nat.not_lt_of_ge (show i.val≤j.val from le)) lt_
instance {n k:ℕ} (i:Code n k):Decidable (first i):=by unfold first;infer_instance
def active {n k:ℕ} (F:Form (Fin n)) (i:Code n k):Prop:=first i∧clause i∈F
instance {n k:ℕ} (F:Form (Fin n)) (i:Code n k):Decidable (active F i):=by unfold active;infer_instance
theorem number {n k:ℕ} (F:Form (Fin n)) (w:widthAtMost F k) (p:Cl (Fin n)→Prop) [DecidablePred p]:
    (Finset.univ.filter (fun i:Code n k=>active F i∧p (clause i))).card=(F.filter p).card:=by
  classical
  apply Finset.card_bij (fun i _=>clause i)
  · intro i hi;obtain ⟨_,⟨⟨_,mem_⟩,hit⟩⟩:=Finset.mem_filter.mp hi;exact Finset.mem_filter.mpr ⟨mem_,hit⟩
  · intro i hi j hj eq_;exact unique (Finset.mem_filter.mp hi).2.1.1 (Finset.mem_filter.mp hj).2.1.1 eq_
  · intro C hc;obtain ⟨h,good⟩:=Finset.mem_filter.mp hc
    obtain ⟨i,lead,e⟩:=representative C (w C h)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨lead,e ▸ h⟩,e ▸ good⟩,e⟩
end Paper7.MainUniform.SparseCodes
#print axioms Paper7.MainUniform.SparseCodes.cover
#print axioms Paper7.MainUniform.SparseCodes.number
