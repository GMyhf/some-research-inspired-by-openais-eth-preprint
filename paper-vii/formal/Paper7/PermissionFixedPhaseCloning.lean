import Paper7.PermissionOrderedCloneDegrees

/-! A regularly indexed implication cycle per declared variable. A phase
is available for each chronological occurrence, including all repeated
and complementary literals. All owners and phases have numerical names. -/
namespace Paper7.PermissionFixedPhaseCloning
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionOrderedClonePaths
open scoped Classical BigOperators
variable {n:ℕ} (F:CNF (Fin n))
abbrev sites (n h:ℕ):=Fin n×Fin (h+1)
def spot {h:ℕ} (z:sites n h):Fin (n*(h+1)):=finProdFinEquiv z
def site (p:Position F):sites n (total F):=(owner F p,(numbering F p).succ)
def next {h:ℕ} (z:sites n h):sites n h:=(z.1,finRotate (h+1) z.2)
def copies:CNF (sites n (total F)):=List.ofFn (fun i:Fin F.length=>List.ofFn (fun j:Fin F[i].length=>
  (site F ⟨i,j⟩,F[i][j].2)))
def links (n h:ℕ):CNF (sites n h):=List.ofFn (fun i:Fin (n*(h+1))=>
  let z:=finProdFinEquiv.symm i;link z (next z))
def core:=copies F++links n (total F)
def formula:=rename spot (core F)
theorem equal_ (h:ℕ) (y:sites n h→Bool) (ok:Holds (links n h) y):∀z,y z=y (z.1,0):=by
  have forward (z:sites n h):(y z).toNat≤(y (next z)).toNat:=by
    apply (link_holds ..).mp
    apply ok;apply List.mem_ofFn.mpr;exact ⟨finProdFinEquiv z,by rw [Equiv.symm_apply_apply]⟩
  let e:=Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate (h+1))
  have both (z:sites n h):y z=y (next z):=by
    have sum_:(∑z,(y z).toNat)=∑z,(y (next z)).toNat:=(Equiv.sum_comp e (fun z=>(y z).toNat)).symm
    have eq:=(Finset.sum_eq_sum_iff_of_le (fun z _=>forward z)).mp sum_ z (Finset.mem_univ z)
    cases h1:y z <;> cases h2:y (next z) <;> simp_all
  rintro ⟨v,i⟩;induction i using Fin.induction with
  | zero=>rfl
  | succ i ih=>
    have p:=both (v,i.castSucc)
    change y (v,i.castSucc)=y (v,finRotate (h+1) i.castSucc) at p
    have nxt:finRotate (h+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
    rw [nxt] at p;exact p.symm.trans ih

theorem constant_ (h:ℕ) (x:Fin n→Bool):Holds (links n h) (x∘Prod.fst):=by
  intro C mem;obtain ⟨_,rfl⟩:=List.mem_ofFn.mp mem;apply (link_holds ..).mpr;exact le_rfl
theorem erase_:rename Prod.fst (copies F)=F:=by
  simp only [rename,copies,List.map_ofFn,Function.comp_def,site,owner,Prod.mk.eta];simp
def models:{z:sites n (total F)→Bool //Holds (core F) z}≃{x:Fin n→Bool //Holds F x} where
  toFun z:=⟨fun v=>z.val (v,0),by
    obtain ⟨a,b⟩:=(holds_append ..).mp z.property
    have same:z.val=(fun v=>z.val (v,0))∘Prod.fst:=funext (equal_ _ _ b)
    rw [same,←holds_rename,erase_] at a;exact a⟩
  invFun x:=⟨x.val∘Prod.fst,(holds_append ..).mpr ⟨by rw [←holds_rename,erase_];exact x.property,constant_ _ _⟩⟩
  left_inv z:=by apply Subtype.ext;funext t;exact (equal_ _ _ ((holds_append ..).mp z.property).2 t).symm
  right_inv _:=rfl
def numeric:{z:Fin (n*(total F+1))→Bool//Holds (formula F) z}≃{x:Fin n→Bool//Holds F x}:=
  (Equiv.subtypeEquiv (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)).trans (models F)
theorem count_:Nat.card {z:Fin (n*(total F+1))→Bool//Holds (formula F) z}=Nat.card {x:Fin n→Bool//Holds F x}:=Nat.card_congr (numeric F)
theorem length_:(formula F).length=F.length+n*(total F+1):=by simp [formula,core,links,copies,rename]

#print axioms count_
end Paper7.PermissionFixedPhaseCloning
