import Paper7.GlobalLayoutCatalogWriter
import Paper7.OrdinaryMenuBoundaryReadBits
import Paper7.OrdinaryMenuCountFields

/-! Invoke the genuine Lagrange and tapered Hermite program on the
positive parent and its reconstructed quotient-ring rows. Its first
coordinate is the exact count at the original root precision. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NativeBinary NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original
open OrdinaryMenuDecode PermissionCoordinateInput PermissionModulusSchedule PermissionJetRingRegisters
open CircuitLanguages
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
def coordArray (q:(shape three).Probe) : ℕ→ℕ→FinitePrecision.Word ((shape three).width q.1) :=
  let g:=grid three q.1.1
  array g.f g.hm g.deg (g.ordinate (RootJob.point three q.1) q.2.val)
theorem words : Prints ((shape three).midCoord (reply three)) (fun q=>NativeBinary.encode ((shape three).width q.1.1) (word three q)) := by
  let S:=(shape three).midCoord (reply three)
  let width:=fun q:(shape three).Coord=>(shape three).width q.1.1
  let f:=fun q:(shape three).Coord=>q.1.1
  let n:=((copy S).first.first.then_ (((shape three).barePoint (reply three)).reindex f)).then_ ((programs three).width.reindex f)
  apply (vector S width (fun q i=>(word three q).val.testBit i.val) n (furnished three)).congr
  intro q
  exact (low_digits (width q) (word three q).val).symm
theorem blocks : Prints ((shape three).midProbe (reply three))
    (fun q=>xBlock ((shape three).width q.1) 1 ((shape three).basis q.1.1) (coordArray three q)) := by
  let S:=(shape three).midProbe (reply three)
  let k:=fun q:(shape three).Probe=>(shape three).basis q.1.1
  have ext:=((copy S).first.first.first.then_ ((programs three).basis.reindex (fun q:(shape three).Probe=>q.1.1)))
  apply (ChoiceGrid.collect S k (fun q i=>NativeBinary.encode ((shape three).width q.1) (coordArray three q 0 i.val)) ext (words three)).congr
  intro q
  unfold xBlock PermissionCoordinateInput.words
  rw [Nat.one_mul,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have inside:i.val<(shape three).basis q.1.1:=i.isLt
  exact congrArg (NativeBinary.encode ((shape three).width q.1)) (congrArg₂ (coordArray three q)
    (Nat.div_eq_of_lt inside).symm (Nat.mod_eq_of_lt inside).symm)
abbrev sampleRow (q:(shape three).Point) := (grid three q.1).sampled (RootJob.point three q)
theorem rows : Prints ((shape three).midPoint (reply three)) (fun q=>(sampleRow three q).file) := by
  let S:=(shape three).midPoint (reply three)
  let base:=(shape three).barePoint (reply three)
  have count:=base.then_ (programs three).probes
  have data : Prints S (fun q=>(sampleRow three q).data):=by
    apply (ChoiceGrid.collect S (shape three).probes (fun q i=>
      xBlock ((shape three).width q) 1 ((shape three).basis q.1) (coordArray three ⟨q,i⟩)) count (blocks three)).congr
    intro q
    change _=(List.range ((shape three).probes q)).flatMap _
    rw [←List.map_coe_finRange,List.flatMap_map]
    rfl
  exact (base.then_ (node_file three)).both data
theorem full_menu : Prints ((shape three).medium (reply three)) (fun j=>(grid three j).incoming) := by
  let S:=(shape three).medium (reply three)
  have size:Num S (shape three).nodes:=(copy S).first.then_ (programs three).nodes
  let emitted:=GlobalLayout.CatalogWriter.frames (fun (j:Job (δ:=δ)) i=>(sampleRow three ⟨j,i⟩).file) size (rows three)
  apply ((copy S).first.then_ (parent_file three)).both (emitted.congr ?_)
  intro j
  rw [NativeDfsActive.Parent.order,List.map_ofFn]
  rfl
theorem output : Prints ((shape three).medium (reply three)) (fun j=>(grid three j).output) :=
  (full_menu three).then_ (Grid.ordinary.reindex (grid three))
def scalar (j:Job (δ:=δ)) := NativeBinary.encode (j.l.p.n+1) (j.models:FinitePrecision.Word (j.l.p.n+1))
theorem first_block (j:Job (δ:=δ)) : ∃rest:Files.Word,(grid three j).output=scalar j++rest := by
  let g:=grid three j
  let w:=g.z.p
  let f:=fun i=>array g.f g.hm g.deg (Placed.reduceAt g.f w g.z.ell (NativeNetwork.contraction g.N)) (i/g.ext) (i%g.ext)
  have pos:0<g.live.H.C:=by
    change 0<1*degree j.l.scale
    rw [Nat.one_mul]
    exact (PermissionModulusSchedule.capacity _).2.2.1
  have first {n:ℕ} (positive:0<n):∃rest:Files.Word,PermissionCoordinateInput.words w n f=NativeBinary.encode w (f 0)++rest:=by
    cases n with
    |zero=>omega
    |succ n=>
      unfold PermissionCoordinateInput.words
      rw [List.range_succ_eq_map,List.flatMap_cons]
      exact ⟨_,rfl⟩
  obtain ⟨tail,eq_⟩:=first pos
  refine ⟨tail,eq_.trans ?_⟩
  apply congrArg (fun pre=>pre++tail)
  apply congrArg (NativeBinary.encode w)
  change array _ _ _ _ (0/g.ext) (0%g.ext)=_
  rw [Nat.zero_div,Nat.zero_mod]
  exact origin three j
theorem recovered : Prints ((shape three).medium (reply three)) (fun j=>Fields.natField j.models) := by
  let S:=(shape three).medium (reply three)
  let tail:=fun j:Job (δ:=δ)=>Classical.choose (first_block three j)
  have n:Num S (fun j=>j.l.p.n+1):=(copy S).first.then_ (n_.successor.reindex (fun j:Job (δ:=δ)=>j.l.p))
  let full:=(output three).congr (fun j=>Classical.choose_spec (first_block three j))
  have first:=((n.both full).then_ (splitAt_ scalar tail (fun j:Job (δ:=δ)=>tally (j.l.p.n+1))
    (fun j=>by simp only [tally,List.length_replicate,scalar,enc_len]))).first
  have bits:Prints S (fun j=>List.ofFn (CountFields.digits (j.l.p.n+1) j.models)):=by
    apply first.congr
    intro j
    rw [scalar,encode_cast,low_digits]
    congr 1
  exact bits.then_ (CountFields.canonical _ _ (fun _=>Nat.succ_pos _) (count_width three))
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.full_menu
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.recovered
