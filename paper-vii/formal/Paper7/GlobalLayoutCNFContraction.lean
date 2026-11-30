import Paper7.GlobalLayoutCNFTables
import Paper7.GlobalLayoutCNFActive

/-! The canonical mesh starts with precisely the three integral tables
of the ordinary formula. Reindexing the named edge sum and both
vertex products returns its actual number of satisfying assignments. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFContraction
open CNFPorts CNFGraph CNFLocal CNFTables NativeNetwork SourceFormula CNFCloning SourceHost
open NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open scoped BigOperators Polynomial Classical

variable (p:Form) (R:Type) [CommRing R]
omit [CommRing R] in
theorem sameTables {E V W:Type} [Fintype E] [Fintype V] [Fintype W] {x:E→V} {y:E→W}
    {l l':V→(E→Bool)→R} {r r':W→(E→Bool)→R}
    {hl hr hl' hr'} (leq:l=l') (req:r=r'):
    (NativeNetwork.Net.mk E V W inferInstance inferInstance inferInstance x y l r hl hr)=
      NativeNetwork.Net.mk E V W inferInstance inferInstance inferInstance x y l' r' hl' hr':=by
  cases leq;cases req;rfl

theorem reindexed:contraction (net p R)=contraction (sourceNet p R):=by
  let T:=sourceNet p R
  let es:T.E≃Fin (all_ p):=(named p).symm
  let rs:T.V≃Nm p:=finSumFinEquiv
  let cs:T.W≃Col p:=PermissionDiagonalOrder.numbering p.val.F
  let numbered:=NativeDfsNetwork.reindex T es rs cs
  have leftEq:(net p R).lval=numbered.lval:=by
    funext v σ;obtain ⟨u,rfl⟩:=rs.surjective v
    change (net p R).lval (rowId p u) σ=T.lval (rs.symm (rs u)) (spin p σ)
    rw [Equiv.symm_apply_apply]
    cases u with
    | inl i=>exact variableTable p R i σ
    | inr c=>exact CNFTables.clauseTable p R c σ
  have rightEq:(net p R).rval=numbered.rval:=by
    funext q σ;obtain ⟨i,rfl⟩:=cs.surjective q
    change (net p R).rval (cs i) σ=T.rval (cs.symm (cs i)) (spin p σ)
    rw [Equiv.symm_apply_apply];exact columnTable p R i σ
  have same:net p R=numbered:=sameTables R leftEq rightEq
  calc
    contraction (net p R)=contraction numbered:=congrArg contraction same
    _=contraction T:=NativeDfsNetwork.reindexed T es rs cs

theorem counted:contraction (net p R)=(Nat.card (OrdinaryPermissions.model p.val.F):R):=by
  rw [reindexed,sourceNet,subdivision,tensor_value,CNFPortNetwork.models_sum]
  simp [OrdinaryPermissions.model,Nat.card_eq_fintype_card]

theorem entryBound (i:Fin (p.val.n+p.val.m+PermissionDiagonalOrder.total p.val.F)) (bs):
    CNFDirect.value p i bs≤2:=by
  refine Fin.addCases (fun v=>?_) (fun _=>?_) i
  · rw [CNFDirect.value,Fin.addCases_left]
    refine Fin.addCases (fun _=>?_) (fun c=>?_) v
    · rw [CNFDirect.left,Fin.addCases_left];exact copy_limit _
    · rw [CNFDirect.left,Fin.addCases_right];exact (clause_limit _ _).trans (by decide)
  · rw [CNFDirect.value,Fin.addCases_right];exact copy_limit _

theorem integral (f:TruncatedProbeMenu.Base[X]) (w n:ℕ) (fit:n<2^w):
    Placed.rootIntegral f 1 (fun _=>(n:FinitePrecision.Word w))=n:=by
  simp only [Placed.rootIntegral,JetEntrances.representative,Fin.sum_univ_one,Fin.val_zero,Polynomial.monomial_zero_left,ZMod.val_natCast,Nat.mod_eq_of_lt fit,map_natCast]

theorem seedValue: (seed (CNFDirect.problem p)).network=net p (Integral (all_ p) 1):=by
  unfold Leaf.network net
  apply congrArg₂ (fromPorts _ _)
  · funext v bs
    change Placed.rootIntegral _ 1 (fun _=>(CNFDirect.value p (Fin.castAdd _ v) bs:FinitePrecision.Word (precision p)))=_
    rw [integral _ _ _ (fits p (entryBound p _ _)),CNFDirect.value,Fin.addCases_left]
  · funext v bs
    change Placed.rootIntegral _ 1 (fun _=>(CNFDirect.value p (Fin.natAdd _ v) bs:FinitePrecision.Word (precision p)))=_
    rw [integral _ _ _ (fits p (entryBound p _ _)),CNFDirect.value,Fin.addCases_right]

def Ordinary (l:Leaf) (n:ℕ):Prop:=contraction l.network=(n:Integral l.n.scale l.n.ell)
theorem canonical (old:∀i,Fintype.card (Fiber p.val.F i)≤3) (cap:CNFActive.k≤all_ p):
    let b:=FixedLegal.level (CNFActive.root p old cap)
    contraction (Placed.net b.s b.L b.H)=(Nat.card (OrdinaryPermissions.model p.val.F):b.ring):=by
  let a:=CNFActive.root p old cap
  change Ordinary (FixedLegal.level a).before _
  rw [FixedLegal.before];change contraction (seed (CNFDirect.problem p)).network=_
  rw [seedValue];exact counted p _
end Paper7.GlobalLayout.CNFContraction
#print axioms Paper7.GlobalLayout.CNFContraction.counted
#print axioms Paper7.GlobalLayout.CNFContraction.canonical
