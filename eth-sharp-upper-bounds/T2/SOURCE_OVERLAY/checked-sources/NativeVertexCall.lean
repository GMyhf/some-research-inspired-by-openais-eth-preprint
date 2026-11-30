import NativeVertexIngress
import NativeSideDispatch
import NativeGroupedTests
import NativeGroupedVariable

/-! One actual D1 local evaluator on the original root query ABI, with
the static grouping/canonical incidence-layout certificate explicit.
Left and right are real compiled subcalls, not supplied outputs. -/
noncomputable section
namespace SharpETH.Compact.NativeVertexCall
open Paper7 NativeDfsActive NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Data := NativeGroupedTests.Job ⊕ NativeGroupedVariable.Job

def Data.raw : Data→List Bool := Sum.elim NativeGroupedTests.Job.source NativeGroupedVariable.Job.source
def Data.out : Data→List Bool := Sum.elim NativeGroupedTests.Job.out NativeGroupedVariable.Job.out
def Data.side : Data→Bool := Sum.elim (fun _=>false) (fun _=>true)
def Data.n : Data→Nat := Sum.elim (fun a => IsolatedProduct.qmax a.script.exactJob) (fun _=>0)

structure Input where
  abi : NativeVertexIngress.Job
  data : Data
  joined : abi.ask=data.side::data.raw

def Input.src (a : Input) := a.abi.src
def Input.out (a : Input) := a.data.out

theorem prepared : Computes Input.src (fun a=>a.data.side::a.data.raw) :=
  ((NativeVertexIngress.prepared.reindex Input.abi).congr Input.joined).computes

theorem executes :
    ∃Z : Decider,∃o : Fin Z.k,∃K k : Nat,∀ a : Input,
      let P := K*(a.src.length+1)^k
      ∃ t≤(2^a.data.n+1)*P, FileCall.Returns Z o
        (Fields.word a.src) (Fields.word a.out) t P := by
  obtain ⟨D,o,A,a_,starts⟩ := prepared
  obtain ⟨L,l,B,b,left⟩ := NativeGroupedTests.executed
  obtain ⟨R,r,C,c,right⟩ := NativeGroupedVariable.executed
  obtain ⟨M,m,H,h,dispatch⟩ := NativeSideDispatch.binds L l R r
  let pre := fun n : Nat=>A*(n+1)^a_
  let size := fun n=>n+pre n+1
  let cut := fun n=>H*(size n)^h
  let work := fun n=>B*(size n)^b+C*(size n)^c
  have poly : PolyBound (fun n=>pre n+1+cut n+work n) := by
    dsimp [pre,size,cut,work]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,room_⟩ := poly
  refine ⟨call D o M,Preparation.slot o m,K,k,?_⟩
  intro a
  let n := a.src.length
  let P := K*(n+1)^k
  let q := 2^a.data.n+1
  obtain ⟨t,ht,start⟩ := starts a
  have dims : a.data.raw.length+1≤size n := by
    have h := (returned_length start).trans (Nat.add_le_add_left ht _)
    simp only [List.length_cons] at h
    exact h.trans (Nat.le_succ _)
  have p : H*(a.data.raw.length+1)^h≤cut n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dims _)
  have part : ∃u≤q*work n,
      if a.data.side then FileCall.Returns R r (Fields.word a.data.raw) (Fields.word a.out) u (work n)
      else FileCall.Returns L l (Fields.word a.data.raw) (Fields.word a.out) u (work n) := by
    cases aa:a.data with
    | inl x =>
      have hx : a.data.raw=x.source := by rw [aa];rfl
      have out : a.out=x.out := by unfold Input.out;rw [aa];rfl
      have exp : a.data.n=IsolatedProduct.qmax x.script.exactJob := by rw [aa];rfl
      rw [out]
      change ∃u≤q*work n,FileCall.Returns L l (Fields.word x.source) (Fields.word x.out) u (work n)
      obtain ⟨u,hu,res⟩ := left x
      have bound : B*(x.source.length+1)^b≤work n := by
        rw [←hx]
        exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left dims b)).trans (Nat.le_add_right ..)
      exact ⟨u,hu.trans (Nat.mul_le_mul (by rw [←exp]) bound),space_mono res bound⟩
    | inr x =>
      have hx : a.data.raw=x.source := by rw [aa];rfl
      have out : a.out=x.out := by unfold Input.out;rw [aa];rfl
      rw [out]
      change ∃u≤q*work n,FileCall.Returns R r (Fields.word x.source) (Fields.word x.out) u (work n)
      obtain ⟨u,hu,res⟩ := right x
      have bound : C*(x.source.length+1)^c≤work n := by
        rw [←hx]
        exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left dims c)).trans (Nat.le_add_left ..)
      exact ⟨u,hu.trans (bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),space_mono res bound⟩
  obtain ⟨u,hu,entry⟩ := part
  obtain ⟨v,hv,done⟩ := dispatch a.data.side a.data.raw a.out u (work n) entry
  let W := H*(a.data.raw.length+1)^h+work n
  obtain ⟨z,hz,res⟩ := FileCall.executed D o M m _ _ _ t v (pre n) W start done
  have total : pre n+1+cut n+work n≤P := room_ n
  have overhead : pre n+1+cut n≤q*(pre n+1+cut n) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have v_ : v≤cut n+u := hv.trans (Nat.add_le_add_right p _)
  have sum : z≤pre n+1+cut n+u := by change t≤pre n at ht;omega
  have hz_ : z≤q*P := by
    have e := sum.trans (Nat.add_le_add overhead hu)
    rw [←Nat.mul_add] at e
    exact e.trans (Nat.mul_le_mul_left q total)
  have sp : max (pre n) W≤P := max_le (by omega) (by dsimp [W];omega)
  exact ⟨z,hz_,space_mono res sp⟩

open PermissionCoordinateInput NativeDfsLeaf.OwnerFile

theorem source_width (g : OriginalGraph) (σ : Fin g.E→Bool) (i : Fin (g.V+g.H))
    (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell) :
    ((Query.mk (localJob g f).geom σ i).ports).length≤g.E := by
  have h := combined_port (localJob g f).geom (fun _ bits => bits) σ i
  change rowEntry g.x g.y (fun _ bits=>bits) (fun _ bits=>bits) σ i = _ at h
  rw [←h]
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [rowEntry,Fin.addCases_left,left_ports,native_sourceBits,sourceBits,List.length_map,portIds]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  · rw [rowEntry,Fin.addCases_right,right_ports,native_sourceBits,sourceBits,List.length_map,portIds]
    exact (List.length_filter_le ..).trans_eq List.length_finRange

def queryWord (g : OriginalGraph) (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell)
    (σ : Fin g.E→Bool) (i : Fin (g.V+g.H)) :=
  (Query.mk (localJob g f).geom σ i).ports

structure Layout (g : OriginalGraph) (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell) (q : Nat) where
  table : Fin (g.V+g.H)→NativeVertexIngress.Packet
  sealed : g.descriptor=NativeVertexIngress.book_for g table
  data : (Fin g.E→Bool)→Fin (g.V+g.H)→Data
  limit : ∀ σ i,(data σ i).n≤q
  packet : ∀ σ i,
    (table i).side::(table i).request (queryWord g f σ i) =
      (data σ i).side::(data σ i).raw
  semantic : ∀ σ i,(data σ i).out =
    words g.p g.ell (finiteReads g.p g.ell (f i (queryWord g f σ i)))

def Layout.call {g f q} (layout : Layout g f q) (σ : Fin g.E→Bool) (i : Fin (g.V+g.H)) : Input :=
  ⟨⟨g,layout.table,i,queryWord g f σ i,layout.sealed⟩,layout.data σ i,layout.packet σ i⟩

def inputCap (g : OriginalGraph) := 2*g.descriptor.length+2*g.width+g.E+2

theorem sized {g f q} (L : Layout g f q) (σ : Fin g.E→Bool) (i : Fin (g.V+g.H)) :
    (L.call σ i).src.length ≤ inputCap g := by
  simp only [Layout.call,Input.src,NativeVertexIngress.Job.src,
    NativeDfsLeaf.Product.pair_size,CircuitEncoding.Code.field_length,inputCap]
  have h := source_width g σ i f
  change (queryWord g f σ i).length≤g.E at h
  omega

/-- Source-side local validity, not a claim that the grouping or descriptor
comes for free. Explicit table bytes and mathematical layout certified. -/
theorem actual_valid :
    ∃D : Decider,∃o : Fin D.k,∃K k : Nat,
      ∀(g : OriginalGraph) (f : Fin (g.V+g.H)→List Bool→Jet g.p g.ell) (q : Nat),
      Layout g f q →
      let P := K*(inputCap g+1)^k
      (localJob g f).valid D o ((2^q+1)*P) P := by
  obtain ⟨D,o,K,k,run⟩ := executes
  refine ⟨D,o,K,k,?_⟩
  intro g f q L
  dsimp only
  rw [localJob_valid]
  intro σ i
  dsimp only
  let a := L.call σ i
  obtain ⟨t,ht,res⟩ := run a
  have s := sized L σ i
  have o_ : a.out = words g.p g.ell (finiteReads g.p g.ell (f i (queryWord g f σ i))) :=
    L.semantic σ i
  have increase : K*(a.src.length+1)^k≤K*(inputCap g+1)^k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right s 1) _)
  have n : 2^a.data.n+1≤2^q+1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (L.limit σ i)) 1
  refine ⟨t,ht.trans (Nat.mul_le_mul n increase),?_⟩
  rw [o_] at res
  exact space_mono res increase

#print axioms source_width
#print axioms actual_valid
#print axioms prepared
#print axioms executes
end SharpETH.Compact.NativeVertexCall
