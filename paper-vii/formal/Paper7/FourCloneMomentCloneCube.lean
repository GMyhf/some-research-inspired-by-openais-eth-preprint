import Paper7.FourCloneMomentFreeBits
import Paper7.FourCloneMomentCNF
/-! Release exactly one independent bit for each chosen real clone
equality column. A nonsupported physical old assignment contributes
zero. On a supported assignment every protected table is one and
the other old tensors are invariant under its free spins. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable (U:Finset (V×Fin 4))
def freed (i:Wire G):Option U:=
  if i.2 then none else if h:cloneId G regular i.1∈U then some ⟨_,h⟩ else none
def pivot (u:U):Wire G:=(representative G u.val,false)
omit [Fintype V] in
theorem pivot_label (u:U):freed G regular U (pivot G U u)=some u:=by simp [freed,pivot,u.property]
theorem agree (x:Wire G→Bool) (good:∀u:U,colAccept G regular (fun _=>false) (.inl u.val) x=true):
    FreeBits.Agrees (freed G regular U) (pivot G U) x:=by
  rintro ⟨i,b⟩ u hit
  cases b
  · by_cases h:cloneId G regular i∈U
    · have raw : (⟨cloneId G regular i,h⟩:U)=u:=by simpa [freed,h] using hit
      subst u
      exact (of_decide_eq_true (good ⟨_,h⟩):∀j,cloneId G regular j=cloneId G regular i→_) i rfl
    · simp [freed,h] at hit
  · simp [freed] at hit
theorem old_zero {R:Type} [CommRing R] (σ:V→Bool) (x:Wire G→Bool) (bad:¬FreeBits.Agrees (freed G regular U) (pivot G U) x):
    (∏j,(network G regular R σ).rval j x)=0:=by
  classical
  have no:¬∀u:U,colAccept G regular (fun _=>false) (.inl u.val) x=true:=fun h=>bad (agree G regular U x h)
  obtain ⟨u,neg_⟩:=Classical.not_forall.mp no
  apply Finset.prod_eq_zero (Finset.mem_univ (.inl u.val))
  change numeral (R:=R) (colAccept G regular (fun _=>false) (.inl u.val) x)=0
  simp [numeral,neg_]
omit [Fintype V] in
theorem freed_const (e:Wire G) (j:Column G) (belongs:owner G regular e=j)
    (out:∀u:U,j≠.inl u.val):freed G regular U e=none:=by
  rcases e with ⟨p,b⟩;cases b
  · by_cases in_:cloneId G regular p∈U
    · exact (out ⟨_,in_⟩ belongs.symm).elim
    · simp [freed,in_]
  · rfl
theorem protected_table (u:U) (σ:V→Bool) (q:FreeBits.Outside (freed G regular U)→Bool) (x:U→Bool):
    colAccept G regular σ (.inl u.val) (FreeBits.extract (freed G regular U) q x)=true:=by
  apply decide_eq_true;intro p at_
  have label:freed G regular U (p,false)=some u:=by simp [freed,at_,u.property]
  rw [show (representative G u.val,false)=pivot G U u from rfl]
  simp [FreeBits.extract,label,pivot_label G regular U u]
theorem unchanged {R:Type} [CommRing R] (σ:V→Bool) (q:FreeBits.Outside (freed G regular U)→Bool) (x y:U→Bool):
    (∏j,(network G regular R σ).rval j (FreeBits.extract (freed G regular U) q x))=
      ∏j,(network G regular R σ).rval j (FreeBits.extract (freed G regular U) q y):=by
  classical
  apply Finset.prod_congr rfl;intro j _
  by_cases chosen:∃u:U,j=Sum.inl u.val
  · obtain ⟨u,rfl⟩:=chosen;change numeral _=numeral _;rw [protected_table,protected_table]
  · apply (network G regular R σ).rlocal
    intro e he
    have out:=freed_const G regular U e j he (fun u eq_=>chosen ⟨u,eq_⟩)
    simp [FreeBits.extract,out]
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.old_zero
#print axioms Paper7.FourCloneMoment.CNF.unchanged
