import SharpFlowerLeafDecode
import SharpFlowerLeafBypass
import SharpFlowerCanonicalSourceResources

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 Paper7.MainSparse Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open CanonicalSource

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

local instance (x : BareRaw) : Decidable (LeafBypass.Continue x) :=
  Classical.propDecidable _

def rendered (x : BareRaw) : Word :=
  if LeafBypass.Continue x then pair [true] (SharpUpper.Canonical.source x.vars (codesRows x))
  else LeafBypass.result x

private def tag (x : BareRaw) : Bool := decide (LeafBypass.Continue x)

private theorem marker :
    Prints LeafBypass.result (fun x=>tag x::LeafBypass.result x) := by
  have t : Prints LeafBypass.result (fun x=>[tag x]) := by
    let q (x : BareRaw) := if LeafBypass.Continue x then x.input
      else mask (x.vars+1) (weight (relabelRows x.rows) (fun _=>(1:ℕ)))
    have p : Prints LeafBypass.result (fun x=>pair [tag x] (q x)) := by
      apply (copy LeafBypass.result).congr
      intro x
      by_cases a:LeafBypass.Continue x
      · simp only [q,tag,a,decide_true,if_true, (LeafBypass.continue_positive x a).2.2]
      · simp only [q,tag,a,decide_false,if_false,LeafBypass.direct_correct x a]
    exact p.first
  exact t.append (copy LeafBypass.result)

theorem gate_size (x : BareRaw) :
    (LeafBypass.result x).length+1≤8*(x.input.length+1) := by
  by_cases h:LeafBypass.Continue x
  · rw [(LeafBypass.continue_positive x h).2.2,pair_length]
    simp only [List.length_singleton]
    omega
  · rw [LeafBypass.direct_correct x h,pair_length]
    have q : x.vars≤x.input.length := by
      unfold BareRaw.input
      simp only [pair_length,tally,List.length_replicate]
      omega
    simp only [List.length_singleton,size]
    omega

/-- Direct solved words bypass canonical source writing. Live words are
the exact renderer output in the sender's grammar. -/
theorem bare_poly :
    Nonempty (PolyRoutine BareRaw BareRaw.input rendered) := by
  obtain ⟨gate⟩:=LeafBypass.actual
  obtain ⟨D⟩:=CanonicalSource.actual_poly
  let Y:={x : BareRaw // tag x=true}
  let N:={x : BareRaw // tag x=false}
  let f (x : Y) := x.val
  let source (x : Y) := LeafBypass.result x.val
  have send : Prints source (fun x=>x.val.input) := by
    have e : source=(fun x : Y=>pair [true] x.val.input) := by
      funext x
      exact (LeafBypass.continue_positive x.val (of_decide_eq_true x.prop)).2.2
    rw [e]
    exact snd_ (fun _ : Y=>[true]) (fun x=>x.val.input)
  obtain ⟨A⟩:=PolyRoutine.of_prints send
  let cap := ResourcePoly.len
  have request (x : Y) : x.val.input.length+1≤cap.eval ((source x).length+1) := by
    unfold source
    rw [(LeafBypass.continue_positive x.val (of_decide_eq_true x.prop)).2.2,pair_length]
    change _≤2*[true].length+x.val.input.length+1+1
    omega
  let live := PolyRoutine.comp cap request A (D.reindex f)
  let mid (x : Y) := SharpUpper.Canonical.source x.val.vars (codesRows x.val)
  have finish : Prints mid (fun x=>rendered x.val) := by
    apply ((constant mid [true]).both (copy mid)).congr
    intro x
    simp [rendered,of_decide_eq_true x.prop,mid]
  obtain ⟨B⟩:=PolyRoutine.of_prints finish
  let S:=ResourcePoly.len
  let nCap := ResourcePoly.times (.constant 256) (.power S 3)
  have aBound (x : Y) : (mid x).length+1≤nCap.eval ((source x).length+1) :=
    (CanonicalSource.source_len x.val).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request x) 3))
  let YR:=PolyRoutine.comp nCap aBound live B
  have stop : Prints (fun x : N=>LeafBypass.result x.val) (fun x=>rendered x.val) := by
    apply (copy _).congr
    intro x
    simp [rendered,of_decide_eq_false x.prop]
  obtain ⟨NR⟩:=PolyRoutine.of_prints stop
  obtain ⟨route⟩:=PolyRoutine.of_marked tag marker YR NR
  let cap₀ := ResourcePoly.times (.constant 8) .len
  exact ⟨PolyRoutine.comp cap₀ gate_size gate route⟩

def normalized {k : ℕ} (x : LeafDecode k) : BareRaw :=
  ⟨x.vars,x.request.rawRows.normal⟩

theorem normalized_len {k : ℕ} (x : LeafDecode k) :
    (normalized x).input.length+1≤256*(x.input.length+1)^2 := by
  let S:=x.input.length+1
  have pos : 1≤S := by unfold S;omega
  have nu : x.vars≤S := by
    unfold S
    simp only [LeafDecode.input,LeafDecode.header,pair_length,tally,List.length_replicate]
    omega
  have l : x.request.compact.length+1≤4*S := by
    unfold S
    simp only [LeafDecode.request,LeafDecode.input,LeafDecode.header,ReverseBitmap.compact,
      pair_length,tally,List.length_replicate]
    omega
  have h : x.request.output.length≤x.request.rawRows.src.length := by
    change (records x.request.rawRows.normal).length≤(records x.request.rawRows.raw).length
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ x.request.rawRows.normal_len_le
  have bound : x.request.output.length≤4*(4*S)*(5*S) := by
    apply (h.trans (x.request.raw_size.trans x.request.size_budget)).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ l) (by omega)
  rw [show 4*(4*S)*(5*S)=80*S^2 by ring] at bound
  have Sz : S≤S^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  change (pair (tally x.vars) x.request.output).length+1≤256*S^2
  simp only [pair_length,tally,List.length_replicate]
  omega

/-- The complete exact pre-Tanner leaf boundary: input is only declared
n, its scale, and the real bitmap. Output is a direct n+1-bit count for
empty/false formulas or the exact sender-source byte file on live inputs.
No raw code list, graph, or matrix advice is supplied physically. -/
theorem actual_poly (k : ℕ) :
    Nonempty (PolyRoutine (LeafDecode k) LeafDecode.input (fun x=>rendered (normalized x))) := by
  obtain ⟨decode⟩:=LeafDecode.exists_poly k
  obtain ⟨R⟩:=bare_poly
  let cap:=ResourcePoly.times (.constant 256) (.power .len 2)
  exact ⟨PolyRoutine.comp cap (fun x=>normalized_len x) decode (R.reindex normalized)⟩

/-- Exact scope of the live pre-Tanner branch: the source file parses as
a nonempty positive-domain CNF with bounded signed code words, and each
typed clause is the same mathematical clause as its native mask. -/
theorem sender_domain (x : BareRaw) (h : LeafBypass.Continue x) :
    0<x.vars ∧ 0<(codesRows x).length ∧
    (∀ row∈codesRows x, ∀ c∈row, c<2*x.vars) ∧
    SharpUpper.Canonical.parse (SharpUpper.Canonical.source x.vars (codesRows x))
      =some (x.vars,codesRows x) ∧
    (x.rows.toFinset.image (fun C=>clause ⟨x.vars,C⟩))=relabelRows x.rows := by
  obtain ⟨a,b,_⟩:=LeafBypass.continue_positive x h
  refine ⟨a,by simpa only [codesRows,List.length_map] using b,?_,
    SharpUpper.Canonical.parse_source _ _,?_⟩
  · intro r hr c hc
    obtain ⟨m,_,rfl⟩:=List.mem_map.mp hr
    exact codes_fit ⟨x.vars,m⟩ c hc
  · have eq : (fun C : Finset (Fin (2*x.vars))=>clause ⟨x.vars,C⟩) =
        transportClause (actualLitEquiv x.vars) := by
      funext C
      exact semantics ⟨x.vars,C⟩
    rw [eq]
    rfl

theorem live_no_empty {k : ℕ} (x : LeafDecode k) (h : LeafBypass.Continue (normalized x)) :
    (∅ : Finset (Fin (2*x.vars)))∉(normalized x).rows := by
  apply LeafBypass.continue_no_empty _ h
  intro C c E e hsub
  have f := (x.request.rawRows.semantic).2
  have hc : C∈x.request.rawRows.normal := c
  have he : E∈x.request.rawRows.normal := e
  exact ((f C).mp hc).2 _ ((f E).mp he).1 hsub

theorem direct_legal {k : ℕ} (x : CanonicalStreamExact.Legal (k:=k))
    (h : ¬LeafBypass.Continue (normalized x.leafDecode)) :
    rendered (normalized x.leafDecode)=pair [false]
      (mask (x.vars+1) (weight x.form (fun _=>(1 : ℕ)))) := by
  have p := LeafBypass.direct_correct (normalized x.leafDecode) h
  have form : relabelRows (normalized x.leafDecode).rows=x.form := x.leafDecode_form
  simp only [rendered,if_neg h]
  rw [p,form]
  rfl

theorem rendered_len (x : BareRaw) :
    (rendered x).length+1≤260*(x.input.length+1)^3 := by
  have q := CanonicalSource.source_len x
  let L:=x.input.length+1
  change (SharpUpper.Canonical.source x.vars (codesRows x)).length+1≤256*L^3 at q
  have p : 1≤L := by unfold L; omega
  have p₃ : 1≤L^3 := Nat.pow_pos p
  by_cases h:LeafBypass.Continue x
  · simp only [rendered,if_pos h,pair_length,List.length_singleton]
    change _≤260*L^3
    omega
  · rw [rendered,if_neg h]
    have r := gate_size x
    have g : L≤L^3 := by
      calc L = L*1 := (Nat.mul_one L).symm
      _ ≤ L*(L*L) := Nat.mul_le_mul_left L (Nat.mul_pos p p)
      _ = L^3 := by ring
    change _≤260*L^3
    omega

#print axioms rendered_len
#print axioms live_no_empty
#print axioms direct_legal
#print axioms sender_domain
#print axioms actual_poly
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer



