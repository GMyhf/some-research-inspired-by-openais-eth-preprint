import SharpFlowerSelectResource
import SharpFlowerForkResource

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

local notation "🄿" => ResourcePoly.constant
local notation "🄻" => ResourcePoly.len
local infixl:65 " +ᵣ " => ResourcePoly.plus
local infixl:70 " *ᵣ " => ResourcePoly.times
local infixr:80 " ^ᵣ " => ResourcePoly.power

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace StreamChoice
variable {k : ℕ}

private theorem mark (k : ℕ) : Prints (joined (k:=k)) (fun x=>decide x.good::x.joined) := by
  let s := joined (k:=k)
  have t : Prints s (fun a=>a.x.winner.report) := fst_ _ _
  have b : Prints s (fun a=>pair [decide a.good] (if a.good then
    pair (tally (a.x.winner.fuel-1)) (pair (bits (heart k a.x.winner.hearth))
      (pair (tally a.x.winner.digits.target) a.x.winner.x.body)) else [])) := by
    apply t.congr
    intro a
    by_cases h:a.good
    · have z : a.x.winner.branch := h
      simp [WinnerBranch.report,h,z]
    · have z : ¬a.x.winner.branch := h
      simp [WinnerBranch.report,h,z]
  exact b.first.append (copy s)

private def Positive (k : ℕ) := {a : StreamChoice k // decide a.good=true}
private def Negative (k : ℕ) := {a : StreamChoice k // decide a.good=false}
private def picked (a : Positive k) : StreamFork k := a.val.fork (of_decide_eq_true a.prop)

private theorem load (k : ℕ) :
    Prints (fun x : Positive k=>x.val.joined) (fun x=>(picked x).input) := by
  let src := fun x : Positive k=>x.val.joined
  have left : Prints src (fun a=>a.val.x.winner.report) := fst_ _ _
  have keep : Prints src (fun a=>a.val.source) := snd_ _ _
  have st : Prints src (fun a=>stateFile a.val.x.current.header
      (pair (childFrame a.val.x.current.fuel a.val.x.current.bitmap) a.val.rest)
      (mask a.val.addition.width a.val.addition.old)) := keep.then_ (dropOne _ _)
  exact left.both (st.second.first.second.both st.second.second)

private theorem load_bounds (a : Positive k) :
    (picked a).input.length+1≤8*(a.val.joined.length+1) := by
  change (pair a.val.x.winner.report (pair a.val.rest (mask a.val.addition.width a.val.addition.old))).length+1≤_
  change _≤8*((pair a.val.x.winner.report
    (false::stateFile a.val.x.current.header (pair a.val.x.current.frame a.val.rest)
      (mask a.val.addition.width a.val.addition.old))).length+1)
  simp only [stateFile,pair_length,List.length_cons]
  omega

/-- Real report-based branch dispatch, including both proper-fuel
child bitmaps or the one leaf request. All visible buffers are charged. -/
theorem dispatch_poly (k : ℕ) :
    Nonempty (PolyRoutine (StreamChoice k) StreamChoice.joined StreamChoice.output) := by
  obtain ⟨F⟩:=StreamFork.exists_poly k
  obtain ⟨L⟩:=PolyRoutine.of_prints (load k)
  let Y:=PolyRoutine.comp (🄿 8 *ᵣ 🄻) (fun a=>load_bounds a) L (F.reindex picked)
  have stop : Prints (fun x : Negative k=>x.val.joined) (fun x=>x.val.lf.output) := by
    let r := fun a : Negative k=>a.val.x.winner.report
    let s := fun a : Negative k=>a.val.source
    exact (snd_ r s).then_ (StreamLeaf.actual_leaf_adapter.reindex (fun a : Negative k=>a.val.lf))
  obtain ⟨N⟩:=PolyRoutine.of_prints stop
  have ey : (fun x : Positive k=>(picked x).output) = (fun x : Positive k=>x.val.output) := by
    funext x
    simp only [output,dif_pos (of_decide_eq_true x.prop),picked]
  have en : (fun x : Negative k=>x.val.lf.output) = (fun x : Negative k=>x.val.output) := by
    funext x
    simp only [output,dif_neg (of_decide_eq_false x.prop)]
  exact PolyRoutine.of_marked (fun x : StreamChoice k=>decide x.good) (mark k)
    (ey ▸ Y) (en ▸ N)

theorem joined_len (x : StreamChoice k) :
    let S:=x.source.length+1
    let P:=16*(S+4*S*(S+1))+1
    x.joined.length+1≤8*(24*P+2*P^k)+4*k+18+S := by
  intro S P
  have p : x.x.current.prepared.length+1≤P := Nat.add_le_add_right x.prepared_payload 1
  have pow := Nat.pow_le_pow_left p k
  have raw := x.x.request_len
  have report := x.x.winner.report_len
  change (pair x.x.winner.report x.source).length+1≤_
  rw [pair_length]
  have S0 : x.source.length+1=S := rfl
  omega

theorem search_poly (k : ℕ) :
    Nonempty (PolyRoutine (StreamChoice k) StreamChoice.source StreamChoice.output) := by
  obtain ⟨A⟩:=StreamChoice.select_poly k
  obtain ⟨B⟩:=StreamChoice.dispatch_poly k
  let S:=🄻
  let P:=🄿 16 *ᵣ (S +ᵣ 🄿 4 *ᵣ S *ᵣ (S +ᵣ 🄿 1)) +ᵣ 🄿 1
  let r:=🄿 8 *ᵣ (🄿 24 *ᵣ P +ᵣ 🄿 2 *ᵣ (P ^ᵣ k)) +ᵣ 🄿 (4*k+18) +ᵣ S
  exact ⟨PolyRoutine.comp r (fun x=>x.joined_len) A B⟩

end StreamChoice

namespace TotalStream
variable {k : ℕ}
private def retain (b : Bool) : Word := if b then [true] else []
private theorem retain_nil_ (w : Word) : (w.flatMap retain)=[] ↔ true∉w := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [retain,ih]

private theorem marker (k : ℕ) :
    Prints (input (k:=k)) (fun a=>decide a.ready::a.input) := by
  let s := input (k:=k)
  have v : Prints s (fun a=>stateFile a.current.header
      (pair (pair (tally a.current.fuel) a.current.bitmap) a.rest)
      (mask a.addition.width a.addition.old)) := dropOne _ _
  have fuel : Prints s (fun a=>tally a.current.fuel) := v.second.first.first.first
  have bitmap : Prints s (fun a=>a.current.bitmap) := v.second.first.first.second
  have mark_ := bitmap.then_ (substitute (fun a : TotalStream k=>a.current.bitmap) retain)
  have live_ : Prints s (fun a=>[decide a.ready]) := by
    apply (fuel.ifEmpty (constant s [false])
      (mark_.ifEmpty (constant s [false]) (constant s [true]))).congr
    intro a
    have scanZero : (a.current.bitmap.flatMap retain).length=0 ↔ true∉a.current.bitmap :=
      List.length_eq_zero_iff.trans (retain_nil_ _)
    by_cases f:a.current.fuel=0
    · simp [tally,f,ready]
    · by_cases good : true∈a.current.bitmap
      · simp [tally,f,Nat.pos_of_ne_zero f,ready,good,-List.length_flatMap,scanZero]
      · simp [tally,f,ready,good,-List.length_flatMap,scanZero]
  exact live_.append (copy s)

/-- The complete physical H selector at the original stack/count ABI:
real zero/no-row bypass, normalized reverse, true rank selection,
and both real radix child printers. No unbounded callback hypothesis
appears in this polynomial contract. The separate leaf solver is D. -/
theorem total_search_poly (k : ℕ) :
    Nonempty (PolyRoutine (TotalStream k) TotalStream.input TotalStream.output) := by
  obtain ⟨A⟩:=StreamChoice.search_poly k
  let t := fun x : TotalStream k=>decide x.ready
  let Yes:={x : TotalStream k // t x=true}
  let No:={x : TotalStream k // t x=false}
  let f:=fun a : Yes=>a.val.positive (of_decide_eq_true a.prop)
  let go:=A.reindex f
  have stop : Prints (fun a : No=>a.val.input) (fun a=>a.val.lf.output) :=
    StreamLeaf.actual_leaf_adapter.reindex (fun a : No=>a.val.lf)
  obtain ⟨N⟩:=PolyRoutine.of_prints stop
  have ey : (fun a : Yes=>(f a).output) = (fun a : Yes=>a.val.output) := by
    funext a
    simp only [output,dif_pos (of_decide_eq_true a.prop),f]
  have en : (fun a : No=>a.val.lf.output) = (fun a : No=>a.val.output) := by
    funext a
    simp only [output,dif_neg (of_decide_eq_false a.prop)]
  exact PolyRoutine.of_marked t (marker k) (ey ▸ go) (en ▸ N)

#print axioms total_search_poly
end TotalStream
end ETHSharpOuter.SparseDfs.Flower
