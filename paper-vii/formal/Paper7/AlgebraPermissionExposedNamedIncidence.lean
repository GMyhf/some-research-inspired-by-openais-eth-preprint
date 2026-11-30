import Paper7.AlgebraPermissionExposedNamedSoft
import Paper7.AlgebraPermissionExposedOracleFrames
import Paper7.CNFRenumber

/-! Numerical variable names preserve the actual clause and literal
ordinals, source degrees, schedule dimensions and native precision. -/
namespace Paper7.PermissionExposedNamedIncidence
open DefinitionalCNF CNFCloning PermissionExposedGeometry PermissionExposedRun
  PermissionExposedTrimmedRecords PermissionExposedUsed PermissionExposedPathFields PermissionExposedOrderedPath
  PermissionDiagonalOrder PermissionExposedPathLetters PermissionTransferRank
open scoped Classical

variable {V W:Type} (F:CNF V) (e:V≃W)
def row:Fin F.length≃Fin (rename e F).length:=finCongr (CNFRenumber.clauses F e).symm
theorem arity (c:Fin F.length):(rename e F)[row F e c].length=F[c].length:=by
  change ((rename e F)[c.val]'_).length=F[c].length
  simp only [rename,List.getElem_map,List.length_map];rfl
def positions:Position F≃Position (rename e F):=
  (Equiv.sigmaCongrRight (fun c=>finCongr (arity F e c).symm)).trans
   (Equiv.sigmaCongrLeft (β:=fun i:Fin (rename e F).length=>Fin (rename e F)[i].length) (row F e))
theorem assigned (p:Position F):owner (rename e F) (positions F e p)=e (owner F p):=by
  rcases p with ⟨c,i⟩
  change (((rename e F)[c.val]'_)[i.val]'_).1=e (owner F ⟨c,i⟩)
  simp only [rename,List.getElem_map];rfl
theorem degree (v:V):Fintype.card (Fiber (rename e F) (e v))=Fintype.card (Fiber F v):=by
  let equiv_:= (positions F e).subtypeEquiv (p:=fun p=>owner F p=v) (q:=fun p=>owner (rename e F) p=e v)
    (fun p=>by change owner F p=v ↔ owner (rename e F) (positions F e p)=e v;rw [assigned,Equiv.apply_eq_iff_eq])
  exact (Fintype.card_congr equiv_).symm
theorem width (three:∀C∈F,C.length≤3):∀C∈rename e F,C.length≤3:=by
  intro C hp
  obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hp
  rw [List.length_map];exact three D hD

variable [Fintype V] [Fintype W]
theorem precision_ (p H dt:ℕ):precision (rename e F) p H dt=precision F p H dt:=by
  have n:s (rename e F)=s F:=by rw [s,s,CNFRenumber.clauses,Fintype.card_congr e]
  have edges:m (rename e F)=m F:=by rw [m,m,Fintype.card_congr (positions F e)]
  simp only [precision,PermissionExposedRun.total,k,n,edges]

variable {n:ℕ} (A:CNF (Fin n))
noncomputable def core (u:Sample (Fintype.card (Position A))):=PermissionExposedTrimmedRecords.formula A u.1.val u.2.1.val u.2.2.val
theorem point_precision (u:Sample (Fintype.card (Position A))) (p H dt:ℕ):
    precision (core A u) p H dt=PermissionExposedOracleFrames.widthAt A u p H dt:=by
  rw [core,formula,code,precision_]
  exact PermissionExposedNamedSoft.word_eval
    (fun _ s=>precision (PermissionExposedOrderedPath.actual (trimmed A) s) p H dt) u.1.val u.2.1.val u.2.2.val

theorem small (degree_:∀a,Fintype.card (Fiber A a)≤3) (u:Sample (Fintype.card (Position A))):
    ∀w,Fintype.card (Fiber (core A u) w)≤3:=by
  let G:=trimmed A;let path:=ray u.1.val u.2.1.val u.2.2.val;let a:=PermissionExposedOrderedPath.actual G path
  let named:=varIds G (PermissionExposedCompactRank.ids A) (PermissionExposedPathLetters.length u.1.val u.2.1.val u.2.2.val)
  have bound:=PermissionExposedOrderedPath.bounded G path (fun v=>(PermissionExposedUsed.degree A v).le.trans (degree_ v.val))
  intro w;obtain ⟨v,rfl⟩:=named.surjective w
  exact (degree a named v).le.trans (bound v)
theorem narrow (three:∀C∈A,C.length≤3) (u:Sample (Fintype.card (Position A))):∀C∈core A u,C.length≤3:=
  width _ _ (PermissionExposedOrderedPath.width (trimmed A) _ (PermissionExposedUsed.width A three))
noncomputable def geometry (degree_:∀a,Fintype.card (Fiber A a)≤3) (three:∀C∈A,C.length≤3) (u:Sample (Fintype.card (Position A))):Geometry (core A u):=
  PermissionExposedGreedyGeometry.geometry _ (finCongr (Fintype.card_fin _).symm) (small A degree_ u) (narrow A three u)

#print axioms geometry
#print axioms point_precision
end Paper7.PermissionExposedNamedIncidence
