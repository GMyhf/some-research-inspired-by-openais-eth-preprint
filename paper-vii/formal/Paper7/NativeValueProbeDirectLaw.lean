import Paper7.NativeValueProbeRaised
import Paper7.AlgebraShadowChart

/-! Independent parent edge strings identify exactly one pair of
original row and column assignments. The integral sum has the value
of the actual printed probe before taking any residue representative. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeDirect
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeNetwork NativePackets
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints
set_option maxHeartbeats 800000
abbrev At:=ModeSample.At
abbrev edges (q:At):=q.level.s.E
abbrev spin (q:At):=Fin (edges q)→Bool
def size_ (q:At):ℕ:=edges q+edges q
abbrev Draw:=(q:At)×(Fin (size_ q)→Bool)
def cut (v:Draw):spin v.1×spin v.1:=GlobalParityModulusCoins.cut (edges v.1) (edges v.1) v.2
def yEquiv {R:Type} [CommRing R] {N:Net R} {a B:ℕ} (F:Packing N a B):(N.E→Bool)≃Y F.P where
  toFun x:=fun p i=>x (F.rowWire ⟨p,i⟩)
  invFun:=rowBits F
  left_inv x:=funext (fun e=>congrArg x (F.rowWire.apply_symm_apply e))
  right_inv y:=funext (fun p=>funext (fun i=>congrArg (fun w:Row F.P=>y w.1 w.2) (F.rowWire.symm_apply_apply ⟨p,i⟩)))
def pairs (q:At):(Fin (size_ q)→Bool)≃(Xbits q.level.F.P×Y q.level.F.P):=
  (GlobalParityModulusCoins.cut _ _).trans ((colEquiv q.level.F).prodCongr (yEquiv q.level.F))
def rowForm (v:Draw) (e:Fin (edges v.1)):v.1.level.ring:=
  let q:=v.1;let i:=q.level.F.rowWire.symm e
  form q.level.F.P (weights q.level.F.P q.t.val (q.level.arg q.j.val)) i.1 ((colEquiv q.level.F (cut v).1) i.1) i.2
def affine (v:Draw) (e:Fin (edges v.1)):v.1.level.ring:=
  if (cut v).2 e then rowForm v e else 1-rowForm v e
def vertices (v:Draw):v.1.level.ring:=
  let q:=v.1;let N:=Placed.net q.level.s q.level.L q.level.H
  (∏i,N.lval i (cut v).2)*∏i,N.rval i (cut v).1
def weight (v:Draw):v.1.level.ring:=vertices v*∏e,affine v e

section Geometry
variable {R:Type} [CommRing R] {N:Net R} {a B:ℕ} (F:Packing N a B) (K:MatrixEntry F.P R) (x y:N.E→Bool)
def edgeForm (e:N.E):R:=let i:=F.rowWire.symm e;form F.P K i.1 ((colEquiv F x) i.1) i.2
theorem geometry:
    ((∏v,N.lval v y)*∏v,N.rval v x)*(∏e,if y e then edgeForm F K x e else 1-edgeForm F K x e)=
      leftValue F (yEquiv F y)*rightValue F (colEquiv F x)*∏p,∏i,if (yEquiv F y) p i then
        form F.P K p ((colEquiv F x) p) i else 1-form F.P K p ((colEquiv F x) p) i:=by
  rw [leftValue,rightValue,show rowBits F (yEquiv F y)=y from (yEquiv F).left_inv y,
    show colBits F (colEquiv F x)=x from (colEquiv F).left_inv x]
  apply congrArg (((∏v,N.lval v y)*∏v,N.rval v x)*·)
  let A:=fun e:N.E=>if y e then edgeForm F K x e else 1-edgeForm F K x e
  apply (F.rowWire.prod_comp A).symm.trans
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl;intro p _
  apply Finset.prod_congr rfl;intro i _
  have h:edgeForm F K x (F.rowWire ⟨p,i⟩)=form F.P K p ((colEquiv F x) p) i:=
    congrArg (fun u:Row F.P=>form F.P K u.1 ((colEquiv F x) u.1) u.2) (F.rowWire.symm_apply_apply ⟨p,i⟩)
  unfold A;rw [h];rfl
end Geometry

theorem summand (v:Draw):
    let q:=v.1;let F:=q.level.F;let xy:=pairs q v.2
    weight v=leftValue F xy.2*rightValue F xy.1*
      ∏p,∏i,if xy.2 p i then form F.P (weights F.P q.t.val (q.level.arg q.j.val)) p (xy.1 p) i
        else 1-form F.P (weights F.P q.t.val (q.level.arg q.j.val)) p (xy.1 p) i:=
  geometry v.1.level.F (weights _ v.1.t.val (v.1.level.arg v.1.j.val)) (cut v).1 (cut v).2

theorem integral (q:At):(∑d:Fin (size_ q)→Bool,weight ⟨q,d⟩)=(NativeShadow.localPoly q.level.F q.t).eval (q.level.arg q.j.val):=by
  rw [NativeShadow.local_eval];let F:=q.level.F;let K:=weights F.P q.t.val (q.level.arg q.j.val)
  let f:=fun xy:Xbits F.P×Y F.P=>leftValue F xy.2*rightValue F xy.1*
    ∏p,∏i,if xy.2 p i then form F.P K p (xy.1 p) i else 1-form F.P K p (xy.1 p) i
  calc
    _=∑d:Fin (size_ q)→Bool,f (pairs q d):=Finset.sum_congr rfl (fun d _=>summand ⟨q,d⟩)
    _=∑xy:Xbits F.P×Y F.P,f xy:=(pairs q).sum_comp f
    _=_:=Fintype.sum_prod_type f

theorem actual (q:At):q.level.φ q.t (∑d:Fin (size_ q)→Bool,weight ⟨q,d⟩)=(q.level.q q.t).sample (q.level.values q.t) q.j.val:=by
  rw [integral];exact (q.level.ordinate q.t q.j).symm

def rawDraw (v:Draw):Files.Word:=pair (ModeSample.raw v.1) (List.ofFn v.2)
theorem split:Prints rawDraw (fun v=>pair (List.ofFn (cut v).1) (List.ofFn (cut v).2)):=by
  let l:=fun v:Draw=>List.ofFn (cut v).1;let r:=fun v:Draw=>List.ofFn (cut v).2
  have whole:Prints rawDraw (fun v=>l v++r v):=(copy rawDraw).second.congr (fun _=>List.ofFn_add)
  have len:Prints rawDraw (fun v=>tally (edges v.1)):=(copy rawDraw).first.then_ ((ProbeRaised.field_ 0).reindex Sigma.fst)
  exact (len.both whole).then_ (splitAt_ l r _ (fun _=>by simp only [l,tally,List.length_replicate,List.length_ofFn]))

end Paper7.NativeValueOracle.ProbeDirect
#print axioms Paper7.NativeValueOracle.ProbeDirect.actual
#print axioms Paper7.NativeValueOracle.ProbeDirect.split
