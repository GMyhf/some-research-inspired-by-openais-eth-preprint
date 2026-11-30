import Paper7.OrdinaryMenuProbeGeometry
import Paper7.OrdinaryMenuProbeBatch

/-! One ordinary verifier for a genuine completed probe on an arbitrary
specified tensor packing. Its nondeterministic choice is two independent
physical-wire assignments and a numerical threshold. All local entries,
matrix rows and the three products are evaluated by deterministic machines. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe.Target
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeNetwork NativePackets NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionModulusSchedule
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
def header (q:Target):=pair (tally q.bits) (pair (tally q.w) (pair (tally q.ell) (tally (degree q.s))))
def layer {k:ℕ} (q:Target)(row:Fin k→Files.Word):=pair (tuple ![q.s,q.w,q.ell])
  (NormalBarrier.QuotientRecovery.FoldFiles.frames (List.ofFn row))
def source (q:Target):=pair q.header (pair (q.layer (fun i=>(q.left i).spec))
  (pair (q.layer (fun i=>(q.right i).spec)) (q.layer (fun i=>(q.edge i).spec))))
def integral (q:Target) (d:Fin q.bits→Bool):Integral q.s q.ell:=
  ((∏v,q.N.lval v (q.Y d))*(∏v,q.N.rval v (q.X d)))*∏e,q.affine d e

def assignments (q:Target):(Fin q.bits→Bool)≃(Xbits q.F.P×NativePackets.Y q.F.P):=
  let e:=Equiv.arrowCongr q.edges (Equiv.refl Bool)
  (GlobalParityModulusCoins.cut _ _).trans ((e.trans (colEquiv q.F)).prodCongr (e.trans (ProbeDirect.yEquiv q.F)))
theorem formula (q:Target):∑d:Fin q.bits→Bool,q.integral d=
    deformation q.F.P (leftValue q.F) (rightValue q.F) (weights q.F.P q.t q.point):=by
  let K:=weights q.F.P q.t q.point
  let f:=fun p:Xbits q.F.P×NativePackets.Y q.F.P=>leftValue q.F p.2*rightValue q.F p.1*
    ∏v,∏i,if p.2 v i then form q.F.P K v (p.1 v) i else 1-form q.F.P K v (p.1 v) i
  calc
    _=∑d:Fin q.bits→Bool,f (q.assignments d):=Finset.sum_congr rfl (fun d _=>ProbeDirect.geometry q.F K (q.X d) (q.Y d))
    _=∑p:Xbits q.F.P×NativePackets.Y q.F.P,f p:=q.assignments.sum_comp f
    _=_:=Fintype.sum_prod_type f

theorem multiplied (q:Target)(d:Fin q.bits→Bool):
    ((∏i,(q.left i).table (d∘(q.left i).ids))*(∏i,(q.right i).table (d∘(q.right i).ids)))*
      (∏i,Affine.Draw.result ⟨q.edge i,d⟩)=q.π (q.integral d):=by
  let l:=fun i:q.N.V=>q.π (q.N.lval i (q.Y d))
  let c:=fun i:q.N.W=>q.π (q.N.rval i (q.X d))
  let a:=fun i:q.N.E=>q.π (q.affine d i)
  have L:(∏i,(q.left i).table (d∘(q.left i).ids))=∏i,l i:=
    (Finset.prod_congr rfl (fun i _=>q.left_eval i d)).trans (q.lefts.prod_comp l)
  have C:(∏i,(q.right i).table (d∘(q.right i).ids))=∏i,c i:=
    (Finset.prod_congr rfl (fun i _=>q.right_eval i d)).trans (q.rights.prod_comp c)
  have A:(∏i,Affine.Draw.result ⟨q.edge i,d⟩)=∏i,a i:=
    (Finset.prod_congr rfl (fun i _=>q.edge_eval i d)).trans (q.edges.prod_comp a)
  rw [L,C,A];simp only [integral,map_mul,map_prod,l,c,a]

variable {α:Type} (lookup:α→Target)
abbrev Layer:=Batch (Target.s∘lookup) (Target.w∘lookup) (Target.ell∘lookup) (Target.bits∘lookup)
def lefts_:Layer lookup where
  count:=Target.v∘lookup
  spec q i:=((lookup q).left i).spec
  value q i d:=((lookup q).left i).table (d∘((lookup q).left i).ids)
def rights_:Layer lookup where
  count:=Target.c∘lookup
  spec q i:=((lookup q).right i).spec
  value q i d:=((lookup q).right i).table (d∘((lookup q).right i).ids)
def edges_:Layer lookup where
  count:=Target.m∘lookup
  spec q i:=((lookup q).edge i).spec
  value q i d:=Affine.Draw.result ⟨(lookup q).edge i,d⟩
local notation "Lhs" => lefts_ lookup
local notation "Rhs" => rights_ lookup
local notation "Eds" => edges_ lookup
theorem left_run:Prints (Lhs).raw (fun x=>((Lhs).bank x).answer):=
  (Lhs).product (Vertex.actual.reindex (fun x:(Lhs).Index=>⟨(lookup x.1.1).left x.2,x.1.2⟩))
theorem right_run:Prints (Rhs).raw (fun x=>((Rhs).bank x).answer):=
  (Rhs).product (Vertex.actual.reindex (fun x:(Rhs).Index=>⟨(lookup x.1.1).right x.2,x.1.2⟩))
theorem edge_run:Prints (Eds).raw (fun x=>((Eds).bank x).answer):=
  (Eds).product (Affine.actual.reindex (fun x:(Eds).Index=>⟨(lookup x.1.1).edge x.2,x.1.2⟩))
def domain:WeightedPaths.Domain α:=⟨Target.source∘lookup,Target.s∘lookup,Target.w∘lookup,Target.ell∘lookup,Target.bits∘lookup,fun p=>(lookup p).integral⟩
local notation "Dom" => domain lookup
theorem dimensions:WeightedPaths.Dimensions (domain lookup):=by
  let p:=(copy (source∘lookup)).first
  exact ⟨p.first,p.second.first,p.second.second.second,p.second.second.first⟩
abbrev Draw:=WeightedPaths.Choice (domain lookup)
def pair_ (v:Draw lookup):=pair (head (lookup v.1).s (lookup v.1).w (lookup v.1).ell)
  (pair (((Lhs).bank v).answer) (pair (((Rhs).bank v).answer) (((Eds).bank v).answer)))
theorem prepared:Prints (WeightedPaths.file Dom) (pair_ lookup):=by
  let p:=copy (WeightedPaths.file Dom)
  let L:=p.first.second.first.both p.second
  let C:=p.first.second.second.first.both p.second
  let A:=p.first.second.second.second.both p.second
  have h:=L.then_ (Lhs).shape
  have fmt:=emits_header Bare.Problem.source (by decide:5≤252) (fun z=>Bare.fields z 2) (Bare.measured 2) 5 le_rfl
  exact (h.then_ (fmt.reindex (fun x:Draw lookup=>((Lhs).bank x).shape))).both
    ((L.then_ (left_run lookup)).both ((C.then_ (right_run lookup)).both (A.then_ (edge_run lookup))))
theorem witness:Prints (WeightedPaths.file Dom) (WeightedPaths.output Dom):=by
  let p:=copy (pair_ lookup)
  let l:=fun v:Draw lookup=>∏i,(Lhs).value v.1 i v.2
  let c:=fun v:Draw lookup=>∏i,(Rhs).value v.1 i v.2
  let a:=fun v:Draw lookup=>∏i,(Eds).value v.1 i v.2
  let s:=fun v:Draw lookup=>(lookup v.1).s;let w:=fun v:Draw lookup=>(lookup v.1).w;let ell:=fun v:Draw lookup=>(lookup v.1).ell
  have one:=computed true s w ell l c (a:=pair_ lookup) p.first p.second.first p.second.second.first
  have two:=computed true s w ell (fun v=>l v*c v) a (a:=pair_ lookup) p.first one p.second.second.second
  apply ((prepared lookup).then_ two).congr;intro v
  apply congrArg (block _ _ _)
  exact multiplied (lookup v.1) v.2

theorem one:∃Z:Input→ℕ,SharpP Z ∧ ∀c:WeightedPaths.Cell Dom,∀j:Fin (lookup c.a).w,
    (Z (Fields.word (WeightedPaths.Cell.source Dom c))).testBit j.val=
      (WeightedPaths.coord Dom c ((lookup c.a).π (deformation (lookup c.a).F.P (leftValue (lookup c.a).F) (rightValue (lookup c.a).F)
        (weights (lookup c.a).F.P (lookup c.a).t (lookup c.a).point)))).val.testBit j.val:=by
  obtain ⟨Z,mem,law⟩:=WeightedPaths.selected_bit Dom (dimensions lookup) (witness lookup)
  exact ⟨Z,mem,fun c j=>by rw [←formula];exact law c j⟩
end Paper7.OrdinaryMenuProbe.Target
#print axioms Paper7.OrdinaryMenuProbe.Target.witness
#print axioms Paper7.OrdinaryMenuProbe.Target.one
