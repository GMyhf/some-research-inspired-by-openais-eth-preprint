import Paper7.FourCloneMomentTriangleGraph
import Paper7.FourCloneMomentColumnPorts

/-! Each of the four equality columns has exactly its original
occurrence and the adjacent two implication literals. The three
nonprivate occurrences are numbered by the input edge's real darts. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open NativeNetwork MainClonedCNF
open scoped Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
def occurrence (v:V) (u:Fin 4):Literal G:=Fin.cases (pin G v) (fun j=>
  let w:=(Triangles.index G reg).symm (v,j);pair_ G w.1 w.2) u
omit [Fintype V] in
theorem endpoint_id (e:G) (b:Bool):
    cloneId G reg (pair_ G e b)=((Triangles.index G reg (e,b)).1,(Triangles.index G reg (e,b)).2.succ):=by cases b <;>rfl
omit [Fintype V] in
theorem occ_owner (v:V) (j:Fin 4):cloneId G reg (occurrence G reg v j)=(v,j):=by
  refine Fin.cases ?_ (fun i=>?_) j
  · rfl
  · change cloneId G reg (pair_ G _ _)=_
    rw [endpoint_id];change ((Triangles.index G reg ((Triangles.index G reg).symm (v,i))).1,((Triangles.index G reg ((Triangles.index G reg).symm (v,i))).2).succ)=_
    rw [Equiv.apply_symm_apply]
omit [Fintype V] in
theorem occ_edge (e:G) (b:Bool):occurrence G reg (cloneId G reg (pair_ G e b)).1 (cloneId G reg (pair_ G e b)).2=pair_ G e b:=by
  rw [endpoint_id];change pair_ G ((Triangles.index G reg).symm (Triangles.index G reg (e,b))).1 ((Triangles.index G reg).symm (Triangles.index G reg (e,b))).2=_
  rw [Equiv.symm_apply_apply]
def localPort (v:V×Fin 4):Fin 3→Literal G:=Fin.cases (occurrence G reg v.1 v.2)
  (Fin.cases (cycle_ G v.1 v.2 false) (fun _=>cycle_ G v.1 (v.2-1) true))
omit [Fintype V] in
theorem local_owner (v:V×Fin 4) (j:Fin 3):cloneId G reg (localPort G reg v j)=v:=by
  fin_cases j
  · exact occ_owner G reg v.1 v.2
  · rfl
  · change (v.1,(v.2-1)+1)=v;simp
def which:Literal G→Fin 3
  | .inl _=>0
  | .inr (.inl _)=>0
  | .inr (.inr (_,_,false))=>1
  | .inr (.inr (_,_,true))=>2
omit [Fintype V] in
theorem which_occ (v:V) (i:Fin 4):which G (occurrence G reg v i)=0:=by
  refine Fin.cases rfl (fun j=>?_) i;rfl
omit [Fintype V] in
theorem which_local (v:V×Fin 4) (j:Fin 3):which G (localPort G reg v j)=j:=by
  fin_cases j
  · exact which_occ G reg _ _
  · rfl
  · rfl
omit [Fintype V] in
theorem get_local (i:Literal G):localPort G reg (cloneId G reg i) (which G i)=i:=by
  rcases i with v|c
  · rfl
  · rcases c with ⟨e,b⟩|⟨v,j,b⟩
    · exact occ_edge G reg e b
    · cases b
      · rfl
      · change cycle_ G v (j+1-1) true=cycle_ G v j true;simp
variable {R:Type} [CommRing R] (σ:V→Bool)
def equalityPorts (v:V×Fin 4):Fin 3≃OldColumns.Port (N:=network G reg R σ) (.inl v) where
  toFun j:=⟨(localPort G reg v j,false),congrArg Sum.inl (local_owner G reg v j)⟩
  invFun p:=which G p.val.1
  left_inv j:=which_local G reg v j
  right_inv p:=by
    rcases p with ⟨⟨i,b⟩,eq_⟩;cases b
    · change Sum.inl (cloneId G reg i)=Sum.inl v at eq_;have e:=Sum.inl.inj eq_;subst v
      exact Subtype.ext (congrArg (fun l=>(l,false)) (get_local G reg i))
    · exact False.elim (Sum.noConfusion eq_)
theorem trivalent (v:V×Fin 4):Fintype.card (OldColumns.Port (N:=network G reg R σ) (.inl v))=3:=
  (Fintype.card_congr (equalityPorts (R:=R) G reg σ v)).symm.trans (Fintype.card_fin _)
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.trivalent
