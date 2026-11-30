import Paper7.AlgebraShadowChart
import Paper7.AlgebraWordReduction

/-! Actual frozen finite modes, numeric public representatives at
creation precision, and their true integral child graphs. -/

namespace Paper7.NativeShadow

open NativeNetwork NativePackets NativeTiles NativeMesh NativePacketSum ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {S A R:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]

structure Order (S A R:Type) [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R] where
  base : TruncatedProbeMenu.Base→+*S
  coeff : S→+*A
  embed : A→+*R
  rational : (embed.comp coeff).comp base=(algebraMap ℚ R).comp NativeCauchy.rationalMap
  chosen : (p:ℕ)→NativeWords.Word S p→S
  represents : ∀p q,NativeWords.reduce S p (chosen p q)=q

noncomputable def orderOfBasis [Algebra TruncatedProbeMenu.Base S] {I:Type} [Fintype I]
    (b:Module.Basis I TruncatedProbeMenu.Base S) (ψ:S→+*A) (ι:A→+*R)
    (h:(ι.comp ψ).comp (algebraMap TruncatedProbeMenu.Base S)=(algebraMap ℚ R).comp NativeCauchy.rationalMap) : Order S A R where
  base:=algebraMap _ _
  coeff:=ψ
  embed:=ι
  rational:=h
  chosen:=NativeWords.least b
  represents:=NativeWords.least_correct b

structure Frozen (S:Type) [CommRing S] {A:Type} (N:Net A) where
  a : ℕ
  B : ℕ
  u : ℕ
  ha : 0<a
  hu : 0<u
  hu_le : u≤a
  F : Packing N a B
  positive : 0<wires F.P
  u_wires : u≤wires F.P
  views : (t:Points a u)→Ownership F (NativePole.level (origin a) t.val) 64
  symbols : (t:Points a u)→Symbols B 64
  printed : ∀t,Printed (views t).tiles (symbols t)
  padding : (t:Points a u)→Padding F (views t)
  probes : (t:Points a u)→Fin (wires F.P*(2^(a+1)-1)+1)→S
  separated : ∀t,NativeProbes.Separated (probes t)

namespace Frozen

variable {N:Net A} (D:Order S A R) (G:Frozen S N)

abbrev Point := Points G.a G.u
abbrev Probe := Fin (wires G.F.P*(2^(G.a+1)-1)+1)
def depth (t:G.Point) := NativePole.level (origin G.a) t.val
omit [CommRing A] in
theorem depth_lt (t:G.Point) : G.depth t<G.a:=t.property.2.trans_le G.hu_le
def index (p:ℕ) (t:G.Point) := p+NativeBudget.extra (wires G.F.P) t
abbrev Exponents (p:ℕ) (t:G.Point) :=
  Pick (SelectedPacket.Modes (G.symbols t) (G.depth t) (G.index p t)) (wires G.F.P)
def feasible (p:ℕ) (t:G.Point) (β:G.Exponents p t) :=
  totalDegreeOf β≤wires G.F.P ∧ SelectedRecurrence.weight (G.symbols t) (fromPick (G.symbols t) β)<G.index p t+1
abbrev Choice (p:ℕ) (t:G.Point) := {β:G.Exponents p t // G.feasible p t β}

noncomputable def posted (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64)
    (k:Fin G.B) (x:Bits (G.views t).tiles g) : A :=
  let q:=G.index p t+1
  D.coeff (D.chosen q (entry (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val
    (NativeWords.reduce S q (G.probes t j)) (fromPick (G.symbols t) β.val) k g (packetBits (G.views t).tiles g x k)))

theorem posted_local (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64) :
    PacketLocal G.F (G.views t) g (posted D G p t j β g) := by
  intro k X Y hr hc
  have eq : packetBits (G.views t).tiles g X k=packetBits _ _ Y k := Prod.ext (funext hr) (funext (fun b=>hc b.1 b.2))
  simp only [posted,eq]

noncomputable def child (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64) : Net A :=
  attach G.F (G.views t) g (posted D G p t j β g) (posted_local D G p t j β g)

theorem smaller (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64) :
    Fintype.card (child D G p t j β g).E<Fintype.card N.E := by
  have hn:=G.positive;rw [wire_count] at hn
  have h:=child_shrinks G.F (G.views t) (G.padding t) hn g
  change Fintype.card (ChildEdge G.F (G.views t) g)<_;omega

theorem posted_reduce (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64)
    (k:Fin G.B) (x:Bits (G.views t).tiles g) :
    NativeWords.reduce A (G.index p t+1) (posted D G p t j β g k x)=
      entry (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val
      (NativeWords.reduce A _ (D.coeff (G.probes t j)))
      (fromPick (G.symbols t) β.val) k g (packetBits (G.views t).tiles g x k) := by
  let q:=G.index p t+1
  let σ:=NativeWords.map D.coeff q
  let τ:TruncatedProbeMenu.Base→+*NativeWords.Word S q:=(NativeWords.reduce S q).comp D.base
  change NativeWords.reduce A q (D.coeff (D.chosen q _))=_
  rw [←NativeWords.map_reduce,D.represents]
  exact NativeReduction.entry_map _ σ τ _ _ _ _ (G.printed t) (active t) (NativeWords.two_zero S q) _ _ _ _

theorem child_reduce (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64) :
    NativeWords.reduce A (G.index p t+1) (contraction (child D G p t j β g))=
    SelectedPacket.value (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val
      (NativeWords.reduce A _ (D.coeff (G.probes t j)))
      (inherited (G.views t).tiles (fun g x=>NativeWords.reduce A _ (retainedRow G.F (G.views t) g x))
        (fun g x=>NativeWords.reduce A _ (retainedCol G.F (G.views t) g x)))
      (fromPick (G.symbols t) β.val) g := by
  rw [child,attached_contraction]
  simp only [map_sum,map_mul,map_prod,inherited,posted_reduce,SelectedPacket.value]

theorem same_probe (p:ℕ) (t:G.Point) (j:G.Probe) :
    NativeWords.reduce A (G.index p t+1) (∑β:G.Choice p t,∏g,contraction (child D G p t j β g))=
    NativeWords.reduce A _ ((localPoly G.F t).eval (D.coeff (G.probes t j))) := by
  let q:=G.index p t+1
  let π:=NativeWords.reduce A q
  let κ:=D.coeff.comp D.base
  rw [local_eval,NativeDeformation.deformation_map]
  have wm : (fun k i j'=>π (weights G.F.P t.val (D.coeff (G.probes t j)) k i j'))=
      weights G.F.P t.val (π (D.coeff (G.probes t j))) := by
    funext k i j';exact NativeReduction.kernel π κ _ _ _ _
  change _=deformation G.F.P (π ∘ leftValue G.F) (π ∘ rightValue G.F) _
  rw [wm]
  have left : π ∘ leftValue G.F=fun y=>∏g,π (retainedRow G.F (G.views t) g (splitRows (G.views t).tiles y g)) := by
    funext y;rw [Function.comp_apply,split_old_row G.F (G.views t),map_prod]
  have right : π ∘ rightValue G.F=fun y=>∏g,π (retainedCol G.F (G.views t) g (splitCols (G.views t).tiles y g)) := by
    funext y;rw [Function.comp_apply,split_old_col G.F (G.views t),map_prod]
  rw [left,right]
  have step:=SelectedRecurrence.weighted_step (G.views t).tiles (G.symbols t) (G.depth_lt t) t.val (π (D.coeff (G.probes t j)))
    (π.comp κ) (NativeWords.two_zero A q) (G.printed t) (active t)
    (fun g x=>π (retainedRow G.F (G.views t) g x)) (fun g x=>π (retainedCol G.F (G.views t) g x))
  rw [step]
  simp only [map_sum,map_prod,child_reduce]
  rw [←sum_filter]
  let f (β:G.Exponents p t) := ∏g,SelectedPacket.value (G.views t).tiles (G.symbols t) (G.depth_lt t)
    t.val (π (D.coeff (G.probes t j))) (inherited (G.views t).tiles
      (fun g x=>π (retainedRow G.F (G.views t) g x)) (fun g x=>π (retainedCol G.F (G.views t) g x)))
      (fromPick (G.symbols t) β) g
  apply Eq.trans (sum_subtype (p:=G.feasible p t) (univ.filter (G.feasible p t)) (by simp) f).symm
  apply sum_congr _ (fun _ _=>rfl)
  ext β;simp [feasible]

#print axioms posted_local
#print axioms smaller
#print axioms posted_reduce
#print axioms child_reduce
#print axioms same_probe

end Frozen
end Paper7.NativeShadow
