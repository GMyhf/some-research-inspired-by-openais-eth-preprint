import Paper7.GlobalLayoutCatalogWriter
import Paper7.OrdinaryMenuRootReplies
import Paper7.OrdinaryMenuCountFields

/-! Reassemble the complete source row blocks at their original tapered
widths. The physical Lagrange and Hermite decoder consumes these very
bytes. Its constant coordinate is the canonical binary number of models. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical NativeBinary
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuDecode
open PermissionCoordinateInput PermissionModulusSchedule PermissionJetRingRegisters
open CircuitLanguages
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
theorem shown_word:Prints (midCoord (δ:=δ) three)
    (fun q=>encode (nominal three q.1.1) (valueWord three q)):=by
  let S:=midCoord (δ:=δ) three
  let d:=fun q:Coord three=>nominal three q.1.1
  let n:=((copy S).first.first.then_ ((rawPoint three).reindex (fun q:Coord three=>q.1.1))).then_
    ((nominal_file three).reindex (fun q:Coord three=>q.1.1))
  apply (vector S d (fun q i=>(valueWord three q).val.testBit i.val) n (restored three)).congr
  intro q;exact (low_digits (d q) (valueWord three q).val).symm

def arrayAt(q:SiteProbe (δ:=δ) three):ℕ→ℕ→FinitePrecision.Word (nominal three q.1):=
  let g:=q.1.1.grid three;array g.f g.hm g.deg (g.ordinate (point three q.1) q.2.val)
theorem shown_block:Prints (midProbe (δ:=δ) three)
    (fun q=>xBlock (nominal three q.1) 1 (fieldN q.1.1) (arrayAt three q)):=by
  let S:=midProbe (δ:=δ) three;let k:=fun q:SiteProbe three=>fieldN q.1.1
  have ext:=((copy S).first.first.first.then_ (field_size.reindex (fun q:SiteProbe three=>q.1.1)))
  apply (ChoiceGrid.collect S k (fun q i=>encode (nominal three q.1) (arrayAt three q 0 i.val)) ext (shown_word three)).congr
  intro q;unfold xBlock words
  rw [Nat.one_mul,←List.map_coe_finRange,List.flatMap_map]
  apply List.flatMap_congr;intro i _
  have inside:i.val<fieldN q.1.1:=i.isLt
  exact congrArg (encode (nominal three q.1)) (congrArg₂ (arrayAt three q)
    (Nat.div_eq_of_lt inside).symm (Nat.mod_eq_of_lt inside).symm)

def sampledAt(q:Place (δ:=δ) three):=(q.1.grid three).sampled (point three q)
theorem shown_row:Prints (midPoint (δ:=δ) three) (fun p=>(sampledAt three p).file):=by
  let S:=midPoint (δ:=δ) three;let R:=rawPoint (δ:=δ) three
  have count:=R.then_ (probes_file three)
  have part:Prints S (fun p=>(sampledAt three p).data):=by
    apply (ChoiceGrid.collect S (probes three) (fun p i=>
      xBlock (nominal three p) 1 (fieldN p.1) (arrayAt three ⟨p,i⟩)) count (shown_block three)).congr
    intro p
    change _=(List.range (probes three p)).flatMap _
    rw [←List.map_coe_finRange,List.flatMap_map];rfl
  exact (R.then_ (node_header three)).both part

theorem prepared_answers:Prints (medium (δ:=δ) three) (fun j=>(j.grid three).incoming):=by
  let S:=medium (δ:=δ) three
  have n:Num S (many three):=(copy S).first.then_ (cardinal_ three)
  have rows:=GlobalLayout.CatalogWriter.frames (fun (j:RootJob δ) i=>(sampledAt three ⟨j,i⟩).file) n (shown_row three)
  apply ((copy S).first.then_ (parent_file three)).both (rows.congr ?_)
  intro j;rw [NativeDfsActive.Parent.order,List.map_ofFn];rfl

theorem whole_output:Prints (medium (δ:=δ) three) (fun j=>(j.grid three).output):=
  (prepared_answers three).then_ (Grid.ordinary.reindex (fun j:RootJob δ=>j.grid three))

theorem initial_word {p n:ℕ}(x:ℕ→FinitePrecision.Word p)(positive:0<n):
    ∃rest:Files.Word,words p n x=encode p (x 0)++rest:=by
  cases n with
  |zero=>omega
  |succ n=>
    unfold words;rw [List.range_succ_eq_map,List.flatMap_cons];exact ⟨_,rfl⟩
theorem scalar_prefix(j:RootJob δ):∃rest:Files.Word,(j.grid three).output=j.scalar++rest:=by
  let g:=j.grid three;let w:=g.z.p
  let f:=fun i=>array g.f g.hm g.deg (Placed.reduceAt g.f w g.z.ell (NativeNetwork.contraction g.N)) (i/g.ext) (i%g.ext)
  have pos:0<g.live.H.C:=by
    change 0<1*degree j.l.scale;rw [Nat.one_mul];exact (PermissionModulusSchedule.capacity _).2.2.1
  obtain ⟨tail,e⟩:=initial_word f pos
  refine ⟨tail,e.trans ?_⟩
  apply congrArg (fun head_=>head_++tail);apply congrArg (encode w)
  change array _ _ _ _ (0/g.ext) (0%g.ext)=_
  rw [Nat.zero_div,Nat.zero_mod];exact count_coordinate three j

theorem recovered:Prints (medium (δ:=δ) three) (fun j=>Fields.natField j.models):=by
  let S:=medium (δ:=δ) three
  let tail:=fun j:RootJob δ=>Classical.choose (scalar_prefix three j)
  have n:Num S (fun j=>j.l.p.n+1):=(copy S).first.then_ (n_.successor.reindex (fun j:RootJob δ=>j.l.p))
  have full:= (whole_output three).congr (fun j=>Classical.choose_spec (scalar_prefix three j))
  have scalar_:=((n.both full).then_ (splitAt_ scalar tail (fun j:RootJob δ=>tally (j.l.p.n+1))
    (fun j=>by simp only [tally,List.length_replicate,scalar,enc_len]))).first
  have digits:Prints S (fun j=>List.ofFn (CountFields.digits (j.l.p.n+1) j.models)):=by
    apply scalar_.congr;intro j
    rw [scalar,encode_cast,low_digits]
    congr 1
  exact digits.then_ (CountFields.canonical _ _ (fun _=>Nat.succ_pos _) (fun j=>j.exact_width three))
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.prepared_answers
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.recovered
