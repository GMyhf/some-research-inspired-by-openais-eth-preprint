import T2ModeMachineDenoted
import TrackWord
import Paper7.NativeDfsLeafMaskFile
import Paper7.NativeDfsBranchExecution
import Paper7.NativeDfsMeasuredIteration



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open NativeDfsLeaf.MaskFile (mask Cursor advanced takeBit)

structure FoldPost where
  p : Nat
  userdata : List Bool
  width : Nat
  stage : Nat
  live : stage<2^width
  acc : Coeff p
  fresh : Coeff p

def FoldPost.common (a : FoldPost) := pair (tally a.p) a.userdata
def FoldPost.state (a : FoldPost) :=
  pair a.common (pair (mask a.width a.stage) (encode a.p a.acc))

def FoldPost.input (a : FoldPost) := pair (encode a.p a.fresh) a.state

def FoldPost.halt (a : FoldPost) := decide (a.stage+1=2^a.width)

def FoldPost.output (a : FoldPost) :=
  a.halt::pair a.common (pair (mask a.width (a.stage+1)) (encode a.p (a.acc+a.fresh)))

/-- After an actual returned scalar coefficient word, increment the
physically measured packed counter and add the coefficient modulo
2^p. No tally of the global counter or integer coefficient is present. -/
theorem actual_mode_fold_post :
    Prints FoldPost.input FoldPost.output := by
  let c := copy FoldPost.input
  let q (a : FoldPost) : Cursor := ⟨a.width,a.stage,a.live⟩
  let u := c.second.second.first.then_ (advanced.reindex q)
  let tail_ := fun a : FoldPost=>mask a.width (a.stage+1)
  have next_ : Prints FoldPost.input tail_ := u.then_ (dropOne FoldPost.halt tail_)
  have flag : Prints FoldPost.input (fun a=>[a.halt]) := u.then_ (takeBit FoldPost.halt tail_)
  let b := fun a : FoldPost=>(⟨a.p,a.acc,a.fresh⟩ : ActualTrack.Job)
  have arg : Prints FoldPost.input (ActualTrack.Job.src ∘ b) :=
    c.second.first.first.both (c.second.second.second.append c.first)
  have added : Prints FoldPost.input (fun a=>encode a.p (a.acc+a.fresh)) :=
    arg.then_ ((ActualTrack.prints_word_op false).reindex b)
  exact flag.append (c.second.first.both (next_.both added))

#print axioms actual_mode_fold_post
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Visit where
  u : DenotedMode
  p : Nat
  stage : Nat
  live : stage < 2 ^ u.buffer.val.bits.length
  cargo : List Bool
  acc : Coeff p
  semantic : Coeff p

abbrev Visit.accepts (a : Visit) :=
  legal a.u.incidences a.u.buffer.val.K a.u.deg

def Visit.fresh (a : Visit) : Coeff a.p := if a.accepts then a.semantic else 0

def Visit.post (a : Visit) : FoldPost :=
  ⟨a.p,a.cargo,a.u.buffer.val.bits.length,a.stage,a.live,a.acc,a.fresh⟩

def Visit.prepared (a : Visit) := pair a.u.file a.post.state

def Visit.env (a : Visit) := pair (pair (tally a.p) (tally a.p)) a.u.compactSource

def Visit.branch (a : Visit) := decide a.accepts :: pair a.env a.post.state

def Visit.countReply (a : Visit) := encode a.p a.semantic

def Visit.branchReply (a : Visit) := encode a.p a.fresh

/-- Same mode, compile its literal physical request, but preserve the
source state bytes across the eventual expensive callback. No legal
mode semantics or count is used to produce this input. -/
theorem physical_visit_frame : Computes Visit.prepared Visit.branch := by
  let p := copy Visit.prepared
  have legalBit := p.first.computes.then_ (measured_actual_mode_guard.reindex Visit.u)
  have mode := p.first.computes.then_ (renders_actual_mode.reindex Visit.u)
  have prec : Prints Visit.prepared (fun a=>tally a.p) := p.second.first.first
  exact legalBit.append (((prec.both prec).computes.both mode).both p.second.computes)

def Visit.dispatchInput (a : Visit) := decide a.accepts :: a.env

theorem sends_only_this_mode : Prints Visit.dispatchInput Visit.env :=
  dropOne (fun a : Visit=>decide a.accepts) Visit.env

/-- A rejected candidate generates an all-zero modulus-sized word on the
actual tape, with no call into the expensive mode evaluator. -/
theorem rejected_reply : Prints Visit.dispatchInput (fun a=>List.replicate a.p false) := by
  have n : Prints Visit.dispatchInput (fun a=>tally a.p) := sends_only_this_mode.first.first
  apply (n.then_ ((substitute tally (fun _=>[false])).reindex Visit.p)).congr
  intro a
  simp [tally,←List.map_eq_flatMap]
theorem rejected_reply_exact (a : Visit) (h : ¬a.accepts) :
    List.replicate a.p false=a.branchReply := by
  unfold Visit.branchReply Visit.fresh
  rw [if_neg h,encode,ZMod.val_zero]
  simp [NativeBinary.low_digits,Nat.zero_testBit,List.ofFn_eq_map,List.map_const']

/-- Independently verify the real physical IF gate; the evaluator's
runtime and its all-prefix head-space are unrelated and both retained.
The syntactic bytes for the reject lane carry only n+1 and a request,
and the arithmetic reply is generated from the measured precision. -/
theorem measured_scalar_dispatch (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e : Nat, ∀ (a : Visit) (T W : Nat),
      (a.accepts → ∃ t≤T,
        FileCall.Returns D o (Fields.word a.env) (Fields.word a.countReply) t W) →
      let P := A*(a.dispatchInput.length+1)^e
      ∃ t≤P+T,
        FileCall.Returns Z z (Fields.word a.dispatchInput) (Fields.word a.branchReply) t (P+W) := by
  obtain ⟨L,l,CL,eL,skip⟩ := rejected_reply.computes
  obtain ⟨R,r,CR,eR,take⟩ := sends_only_this_mode.computes
  let Y := call R r D
  let y := Preparation.slot r o
  let E := max (max eL eR) 1
  let A := CL+CR+12
  refine ⟨Choice.program L l Y y,Choice.output L l Y y,A,E,?_⟩
  intro a T W callback
  dsimp only
  let N := a.dispatchInput.length+1
  let P := A*N^E
  have pos : 0<N := Nat.succ_pos _
  have lpow : N^eL ≤ N^E := Nat.pow_le_pow_right pos
    ((le_max_left eL eR).trans (le_max_left (max eL eR) 1))
  have rpow : N^eR ≤ N^E := Nat.pow_le_pow_right pos
    ((le_max_right eL eR).trans (le_max_left (max eL eR) 1))
  have one : N ≤ N^E :=
    calc
      N = N^1 := (Nat.pow_one _).symm
      _ ≤ N^E := Nat.pow_le_pow_right pos (le_max_right _ _)
  have overhead : 3*a.dispatchInput.length+8 ≤ 12*N^E := by
    have base : 3*a.dispatchInput.length+8 ≤ 12*N := by dsimp [N]; omega
    exact base.trans (Nat.mul_le_mul_left _ one)
  have boundL : CL*N^eL + (3*a.dispatchInput.length+8) ≤ P := by
    have s := Nat.mul_le_mul_left CL lpow
    unfold P A
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have boundR : CR*N^eR + (3*a.dispatchInput.length+8) ≤ P := by
    have s := Nat.mul_le_mul_left CR rpow
    unfold P A
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have obs : Choice.Ports.observed (Fields.word a.dispatchInput)=decide a.accepts :=
    Choice.observed_bit _ _
  by_cases h : a.accepts
  · obtain ⟨t,ht,ev⟩ := callback h
    obtain ⟨v,hv,prep⟩ := take a
    have reply : a.countReply=a.branchReply := by
      unfold Visit.countReply Visit.branchReply Visit.fresh
      rw [if_pos h]
    rw [reply] at ev
    obtain ⟨u,hu,run⟩ := FileCall.executed R r D o _ _ _ _ _ _ _ prep ev
    have selected :
        if Choice.Ports.observed (Fields.word a.dispatchInput) then
          FileCall.Returns Y y (Fields.word a.dispatchInput) (Fields.word a.branchReply) u
            (max (CR*N^eR) W)
        else FileCall.Returns L l (Fields.word a.dispatchInput) (Fields.word a.branchReply) u
            (max (CR*N^eR) W) := by
      rw [obs,decide_eq_true h,if_pos rfl]
      exact run
    obtain ⟨s,hs,finish⟩ := Choice.selected L l Y y _ _ _ _ selected
    refine ⟨s,?_ ,space_mono finish ?_⟩
    · change s≤P+T
      change v≤CR*N^eR at hv
      change s≤3*a.dispatchInput.length+7+u at hs
      omega
    · change max (3*a.dispatchInput.length+5) (max (CR*N^eR) W)≤P+W
      omega
  · obtain ⟨u,hu,run⟩ := skip a
    change FileCall.Returns L l (Fields.word a.dispatchInput)
      (Fields.word (List.replicate a.p false)) u (CL*N^eL) at run
    rw [rejected_reply_exact a h] at run
    have selected :
        if Choice.Ports.observed (Fields.word a.dispatchInput) then
          FileCall.Returns Y y (Fields.word a.dispatchInput) (Fields.word a.branchReply) u (CL*N^eL)
        else FileCall.Returns L l (Fields.word a.dispatchInput) (Fields.word a.branchReply) u
          (CL*N^eL) := by
      rw [obs,decide_eq_false h,if_neg (by decide : false ≠ true)]
      exact run
    obtain ⟨s,hs,finish⟩ := Choice.selected L l Y y _ _ _ _ selected
    refine ⟨s,?_ ,space_mono finish ?_⟩
    · change s≤P+T
      change u≤CL*N^eL at hu
      change s≤3*a.dispatchInput.length+7+u at hs
      omega
    · change max (3*a.dispatchInput.length+5) (CL*N^eL)≤P+W
      omega

def Visit.callFrame (a : Visit) := pair a.dispatchInput a.post.state

theorem measured_visit_pair : Computes Visit.prepared Visit.callFrame := by
  let p := copy Visit.prepared
  have legalBit := p.first.computes.then_ (measured_actual_mode_guard.reindex Visit.u)
  have mode := p.first.computes.then_ (renders_actual_mode.reindex Visit.u)
  have prec : Prints Visit.prepared (fun a=>tally a.p) := p.second.first.first
  exact (legalBit.append ((prec.both prec).computes.both mode)).both p.second.computes

theorem visited_and_committed (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e : Nat,
      ∀ (a : Visit) (t W : Nat),
        FileCall.Returns D o (Fields.word a.dispatchInput)
          (Fields.word a.branchReply) t W →
        let P := A*(a.callFrame.length+a.branchReply.length+1)^e
        ∃ u≤P+t, FileCall.Returns Z z (Fields.word a.callFrame)
          (Fields.word a.post.output) u (P+W) := by
  let p := copy Visit.callFrame
  let q := copy (fun a : Visit=>pair a.branchReply a.callFrame)
  have continuation : Prints (fun a : Visit=>pair a.branchReply a.callFrame)
      (FoldPost.input ∘ Visit.post) := q.first.both q.second.second
  exact callback p.first (continuation.then_ (actual_mode_fold_post.reindex Visit.post)) D o

#print axioms measured_visit_pair
#print axioms visited_and_committed
#print axioms physical_visit_frame
#print axioms rejected_reply
#print axioms rejected_reply_exact
#print axioms sends_only_this_mode
#print axioms measured_scalar_dispatch
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open NativeDfsLeaf.MaskFile (mask)

structure VisitIngress where
  z : Visit
  retained : Nat
  bits_eq : z.u.buffer.val.bits = mask z.u.buffer.val.bits.length z.stage
  precision_eq : z.p = retained+1
  cargo_eq : z.cargo = pair (tally z.u.buffer.val.K)
    (pair (tally z.u.buffer.val.J) (pair (tally retained) z.u.q.input))

def VisitIngress.start (a : VisitIngress) := false :: a.z.post.state

theorem state_query (a : VisitIngress) :
    a.z.post.common =
    pair (tally a.z.p) (pair (tally a.z.u.buffer.val.K)
      (pair (tally a.z.u.buffer.val.J) (pair (tally a.retained) a.z.u.q.input))) := by
  unfold FoldPost.common Visit.post
  exact congrArg (pair (tally a.z.p)) a.cargo_eq

/-- The canonical within-branch running state is enough to emit the exact
unadvised per-mode query without reading any prepared degree-vector bank.
The unary digit width is measured from the same K, and the packed bits
are taken from the actual running state's low-endian counter. -/
theorem reconstruct_visit_from_state :
    Computes VisitIngress.start (Visit.prepared ∘ VisitIngress.z) := by
  let s := VisitIngress.start
  let p := dropOne (fun _ : VisitIngress=>false) (fun a=>a.z.post.state)
  have H := p.first.congr state_query
  let fieldK := H.second.first
  let fieldJ := H.second.second.first
  let fieldQuery := H.second.second.second.second
  have fieldW : Computes s (fun a=>tally a.z.u.buffer.val.width) := by
    have emit := fieldK.computes.then_ (NativeBucket.Width.reads_dimension.reindex
      (fun a : VisitIngress=>a.z.u.buffer.val.K))
    apply emit.congr
    intro a
    exact congrArg tally ((NativeBucket.Width.clog_size a.z.u.buffer.val.K).symm.trans
      (by rfl : Nat.clog 2 (a.z.u.buffer.val.K+1)=a.z.u.buffer.val.width))
  have fieldBits : Computes s (fun a=>a.z.u.buffer.val.bits) := by
    apply p.second.first.computes.congr
    intro a
    exact a.bits_eq.symm
  have mode : Computes s (fun a=>a.z.u.buffer.val.source) :=
    fieldK.computes.both (fieldW.both (fieldJ.computes.both fieldBits))
  exact (fieldQuery.computes.both mode).both p.computes

#print axioms state_query
#print axioms reconstruct_visit_from_state
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- The packed mode-counter visit starts at the actual retained state,
reconstructs the literal mode request, charges even a rejected mode, and
commits the advanced counter and updated residue on that same machine.
The only conditional operation is the legal-mode callback. -/
theorem actual_packed_visit (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e B b C d : Nat,
      ∀ (a : VisitIngress) (T W : Nat),
        (a.z.accepts → ∃ t≤T,
          FileCall.Returns D o (Fields.word a.z.env) (Fields.word a.z.countReply) t W) →
        let P := A*(a.start.length+1)^e
        let Q := B*(a.z.dispatchInput.length+1)^b
        let R := C*(a.z.callFrame.length+a.z.branchReply.length+1)^d
        ∃ u≤P+1+R+Q+T,
          FileCall.Returns Z z (Fields.word a.start)
            (Fields.word a.z.post.output) u (max P (R+(Q+W))) := by
  let prep : Computes VisitIngress.start (Visit.callFrame ∘ VisitIngress.z) :=
    reconstruct_visit_from_state.then_ (measured_visit_pair.reindex VisitIngress.z)
  obtain ⟨F,f,A,e,first⟩ := prep
  obtain ⟨E,i,B,b,dispatch⟩ := measured_scalar_dispatch D o
  obtain ⟨Y,y,C,d,commit⟩ := visited_and_committed E i
  refine ⟨call F f Y,Preparation.slot f y,A,e,B,b,C,d,?_⟩
  intro a T W h
  dsimp only
  obtain ⟨t,ht,src⟩ := first a
  obtain ⟨v,hv,r⟩ := dispatch a.z T W h
  obtain ⟨q,hq,tape⟩ := commit a.z v _ r
  obtain ⟨u,hu,ret⟩ := FileCall.executed F f Y y _ _ _ _ _ _ _ src tape
  exact ⟨u,by omega,ret⟩

#print axioms actual_packed_visit
end SharpETH.Compact.ModeTraversal




set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open NativeDfsLeaf.MaskFile (mask size)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

structure FoldInput where
  p : Nat
  cargo : List Bool
  width : Nat
  coeff : Nat→Coeff p

def FoldInput.acc (a : FoldInput) (j : Nat) := ∑ i∈Finset.range j,a.coeff i

def FoldInput.state (a : FoldInput) (j : Nat) :=
  pair (pair (tally a.p) a.cargo) (pair (mask a.width j) (encode a.p (a.acc j)))

def FoldInput.N (a : FoldInput) := 2^a.width

theorem fixed_state_length (a : FoldInput) (j : Nat) :
    (a.state j).length=(a.state 0).length := by
  simp only [FoldInput.state,NativeDfsLeaf.Product.pair_size,encode_length,size]

theorem transition_payload (a : FoldInput) (j : Nat) (h : j<a.N) :
    let x : FoldPost := ⟨a.p,a.cargo,a.width,j,h,a.acc j,a.coeff j⟩
    x.input=pair (encode a.p (a.coeff j)) (a.state j) ∧
    x.output=decide (j+1=a.N)::a.state (j+1) := by
  dsimp only
  constructor
  · rfl
  · unfold FoldPost.output FoldPost.halt FoldPost.common FoldInput.N FoldInput.state FoldInput.acc
    rw [Finset.sum_range_succ]

/-- One exact within-branch packed-mode loop, conditional on the true
charged one-visit flat tape step. Its state size does not grow with
number of visited modes, and a rejected visit is still counted. -/
theorem controlled_mode_fold (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e : Nat,∀ (a : FoldInput) (T W : Nat),
      (∀ j<a.N, ∃ t≤T,
        NativeDfsControl.FileCall.Returns D o (Fields.word (false::a.state j))
          (Fields.word (decide (j+1=a.N)::a.state (j+1))) t W) →
      let L := (a.state 0).length
      let P := A*(L+1)^e
      ∃ t≤P+a.N*(116*(L+1)+28*T),
        NativeDfsControl.FileCall.Returns Z z (Fields.word (a.state 0))
          (Fields.word (a.state a.N)) t (P+16*W) := by
  obtain ⟨Z,z,A,e,run⟩ := NativeDfsControl.Exchange.Controller.bounded D o
  refine ⟨Z,z,A,e,?_⟩
  intro a T W h
  exact run a.N a.state (a.state 0).length T W (Nat.two_pow_pos _) (fun j _=>(fixed_state_length a j).le) h

#print axioms fixed_state_length
#print axioms transition_payload
#print axioms controlled_mode_fold
end SharpETH.Compact.ModeTraversal

namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Inputs for the semantic specification of a fixed, packed sweep. These
are not extra bytes supplied to the machine: each visit physically
reconstructs its mode from the canonical running state. -/
structure ConnectedSweep where
  fold : FoldInput
  entrance : ∀ j : Nat, j < fold.N → VisitIngress
  start_eq : ∀ j h, (entrance j h).start = false :: fold.state j
  next_eq : ∀ j h, (entrance j h).z.post.output =
    decide (j + 1 = fold.N) :: fold.state (j + 1)

/-- Fixed ordinary rectangular controller made from an actual packed
visit. Its visit-overhead and legal callback bounds are charged together;
the bound includes rejected cells and never stores a bank of mode words. -/
theorem actual_connected_sweep (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e B b C d F f : Nat,
      ∀ (s : ConnectedSweep) (T W X Y V : Nat),
        (∀ j (h : j < s.fold.N),
          let a := s.entrance j h
          a.start.length ≤ X ∧ a.z.dispatchInput.length ≤ Y ∧
          a.z.callFrame.length + a.z.branchReply.length ≤ V ∧
          (a.z.accepts → ∃ t ≤ T,
            NativeDfsControl.FileCall.Returns D o
              (Fields.word a.z.env) (Fields.word a.z.countReply) t W)) →
        let L := (s.fold.state 0).length
        let P := A*(X+1)^e
        let Q := B*(Y+1)^b
        let R := C*(V+1)^d
        let W' := max P (R+(Q+W))
        let T' := P+1+R+Q+T
        let S := F*(L+1)^f
        ∃ t ≤ S+s.fold.N*(116*(L+1)+28*T'),
          NativeDfsControl.FileCall.Returns Z z
            (Fields.word (s.fold.state 0)) (Fields.word (s.fold.state s.fold.N)) t
            (S+16*W') := by
  obtain ⟨V0,v,A,e,B,b,C,d,visit⟩ := actual_packed_visit D o
  obtain ⟨Z,z,F,f,run⟩ := controlled_mode_fold V0 v
  refine ⟨Z,z,A,e,B,b,C,d,F,f,?_⟩
  intro s T W X Y V hs
  dsimp only
  apply run
  intro j hj
  obtain ⟨hx,hy,hv,ok⟩ := hs j hj
  let a := s.entrance j hj
  obtain ⟨u,hu,tr⟩ := visit a T W ok
  have hp : A*(a.start.length+1)^e ≤ A*(X+1)^e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _)
  have hq : B*(a.z.dispatchInput.length+1)^b ≤ B*(Y+1)^b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hy) _)
  have hr : C*(a.z.callFrame.length+a.z.branchReply.length+1)^d ≤ C*(V+1)^d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hv) _)
  have hW : max (A*(a.start.length+1)^e)
      (C*(a.z.callFrame.length+a.z.branchReply.length+1)^d+(B*(a.z.dispatchInput.length+1)^b+W)) ≤
      max (A*(X+1)^e) (C*(V+1)^d+(B*(Y+1)^b+W)) :=
    max_le_max hp (add_le_add hr (add_le_add_right hq W))
  have out := NativeDfsControl.Files.space_mono tr hW
  rw [s.start_eq j hj,s.next_eq j hj] at out
  exact ⟨u,by omega, out⟩

#print axioms actual_connected_sweep
end SharpETH.Compact.ModeTraversal
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open NativeDfsLeaf.MaskFile (mask size)
open NativeIncidenceEnvelope (Query)

structure PackedBranch where
  q : Query
  n : Nat
  J : Nat
  Jpos : 0 < J
  K : Nat
  semantic : Nat → Coeff (n+1)

def PackedBranch.width (b : PackedBranch) := (Nat.clog 2 (b.K+1))*(b.J*b.J)

def PackedBranch.cargo (b : PackedBranch) : List Bool :=
  pair (tally b.K) (pair (tally b.J) (pair (tally b.n) b.q.input))

def PackedBranch.denote (b : PackedBranch) (j : Nat) : DenotedMode :=
  ⟨b.q, ⟨⟨b.K, b.J, mask b.width j, size _ _⟩, b.Jpos⟩⟩

def PackedBranch.fold (b : PackedBranch) : FoldInput :=
  ⟨b.n+1,b.cargo,b.width,fun j =>
    let u := b.denote j
    if legal u.incidences u.buffer.val.K u.deg then b.semantic j else 0⟩

/-- Every cell of the complete physical binary sweep supplies a real
entrance with the same cargo and correct modulo-count state. -/
def PackedBranch.enter (b : PackedBranch) (j : Nat) (h : j < b.fold.N) : VisitIngress := by
  let u := b.denote j
  have wEq : u.buffer.val.bits.length = b.width := size _ _
  have hj : j < 2 ^ u.buffer.val.bits.length := by
    rw [wEq]
    exact h
  exact ⟨⟨u,b.n+1,j,hj,b.cargo,b.fold.acc j,b.semantic j⟩,
    b.n,by change mask b.width j = mask _ j; rw [wEq],rfl,rfl⟩

theorem PackedBranch.enter_start (b : PackedBranch) (j : Nat) (h : j < b.fold.N) :
    (b.enter j h).start = false :: b.fold.state j := by
  change false :: pair (pair (tally (b.n+1)) b.cargo)
    (pair (mask ((mask b.width j).length) j) (encode (b.n+1) (b.fold.acc j))) = _
  rw [size]
  rfl

theorem PackedBranch.enter_next (b : PackedBranch) (j : Nat) (h : j < b.fold.N) :
    (b.enter j h).z.post.output =
      decide (j+1=b.fold.N) :: b.fold.state (j+1) := by
  have eq : (b.enter j h).z.post.width = b.fold.width := size _ _
  have jf := (transition_payload b.fold j h).2
  unfold FoldPost.output FoldPost.halt at jf ⊢
  rw [eq]
  exact jf

def PackedBranch.sweep (b : PackedBranch) : ConnectedSweep :=
  ⟨b.fold,b.enter,b.enter_start,b.enter_next⟩

#print axioms PackedBranch.enter_start
#print axioms PackedBranch.enter_next
#print axioms PackedBranch.sweep
end SharpETH.Compact.ModeTraversal

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- The whole rectangular schedule has uniform polynomial transient
frame sizes, including the rejected modes. This comes from the actual
physical source/guard renderer, not from the magnitude of accepted
degree words or an assumption of sized-out illegal modes. -/
theorem actual_sweep_frame_sizes :
    ∃ G g : Nat, ∀ (s : ConnectedSweep) (j : Nat) (h : j < s.fold.N),
      let a := s.entrance j h
      let L := (s.fold.state 0).length
      let M := G*(L+2)^g
      a.start.length ≤ L+1 ∧ a.z.dispatchInput.length ≤ M ∧
        a.z.callFrame.length+a.z.branchReply.length ≤ M+(L+1) := by
  have render : Computes VisitIngress.start (Visit.callFrame ∘ VisitIngress.z) :=
    reconstruct_visit_from_state.then_ (measured_visit_pair.reindex VisitIngress.z)
  obtain ⟨G,g,bound⟩ := render.size_bound
  refine ⟨G,g,?_⟩
  intro s j h
  dsimp only
  let a := s.entrance j h
  let L := (s.fold.state 0).length
  have sx : a.start.length=L+1 := by
    rw [s.start_eq j h]
    simp only [List.length_cons,fixed_state_length,L]
  have frame : a.z.callFrame.length ≤ G*(L+2)^g := by
    have z := bound a
    change a.z.callFrame.length ≤ G*(a.start.length+1)^g at z
    simpa only [sx,Nat.add_assoc] using z
  have short : a.z.dispatchInput.length ≤ a.z.callFrame.length := by
    rw [Visit.callFrame,NativeDfsLeaf.Product.pair_size]
    omega
  have prec : a.z.p ≤ a.start.length := by
    unfold VisitIngress.start FoldPost.state FoldPost.common
    simp only [List.length_cons,NativeDfsLeaf.Product.pair_size,Visit.post,tally,
      List.length_replicate]
    omega
  have scalar : a.z.branchReply.length ≤ L+1 := by
    simpa only [Visit.branchReply,encode_length,sx] using prec
  exact ⟨sx.le,short.trans frame,add_le_add frame scalar⟩

#print axioms actual_sweep_frame_sizes

/-- No per-frame size premises remain. The actual callback still must
be exact on each legal cell within uniform ordinary time and space. -/
theorem actual_sweep_charged (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A e B b C d F f G g : Nat,
      ∀ (s : ConnectedSweep) (T W : Nat),
        (∀ j (h : j < s.fold.N),
          let a := s.entrance j h
          a.z.accepts → ∃ t ≤ T, NativeDfsControl.FileCall.Returns D o
              (Fields.word a.z.env) (Fields.word a.z.countReply) t W) →
        let L := (s.fold.state 0).length
        let M := G*(L+2)^g
        let P := A*(L+2)^e
        let Q := B*(M+1)^b
        let R := C*(M+(L+1)+1)^d
        let S := F*(L+1)^f
        ∃ t ≤ S+s.fold.N*(116*(L+1)+28*(P+1+R+Q+T)),
          NativeDfsControl.FileCall.Returns Z z
            (Fields.word (s.fold.state 0)) (Fields.word (s.fold.state s.fold.N)) t
            (S+16*(max P (R+(Q+W)))) := by
  obtain ⟨Z,z,A,e,B,b,C,d,F,f,run⟩ := actual_connected_sweep D o
  obtain ⟨G,g,frames⟩ := actual_sweep_frame_sizes
  refine ⟨Z,z,A,e,B,b,C,d,F,f,G,g,?_⟩
  intro s T W legalRun
  let L := (s.fold.state 0).length
  let M := G*(L+2)^g
  have h := run s T W (L+1) M (M+(L+1)) (by
    intro j hj
    obtain ⟨ha,hb,hc⟩ := frames s j hj
    exact ⟨ha,hb,hc,legalRun j hj⟩)
  exact h

#print axioms actual_sweep_charged
end SharpETH.Compact.ModeTraversal