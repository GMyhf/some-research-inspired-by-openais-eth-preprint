import NativeIncidenceQuery
import CanonicalDegreeCutoff
import ActualPascal

/-! Derive a balanced contiguous block directly from measured size n,
group count J>0 and group ordinal h. No boundaries or labels supplied. -/
namespace SharpETH.Compact.NativeBalancedBlock
open Paper7 NativeDfsControl.Files ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeHighTerm (mask)
open SharpETH.Compact.CanonicalDegrees.Cutoff (Ratio ceilRatio ratio_computes)

structure Block where
  n : Nat
  J : Nat
  h : Nat
  pos : 0<J

def Block.src (a : Block) := pair (tally a.n) (pair (tally a.J) (tally a.h))
def Block.b (a : Block) := ceilRatio a.n a.J
def Block.lo (a : Block) := min a.n (a.h*a.b)
def Block.hi (a : Block) := min a.n ((a.h+1)*a.b)
def Block.set (a : Block) : Finset (Fin a.n) :=
  Finset.univ.filter (fun i=>a.lo ≤ i.val ∧ i.val<a.hi)

theorem endpoints (a : Block) : a.lo ≤ a.hi ∧ a.hi ≤ a.n := by
  refine ⟨min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _)),min_le_left ..⟩

theorem measured_ends : Computes Block.src (fun a=>pair (tally a.lo) (tally a.hi)) := by
  let s := Block.src
  let p := copy s
  have q := (p.first.both p.second.first).computes.then_
    (ratio_computes.reindex (fun a : Block=>Ratio.mk a.n a.J a.pos))
  let ctx := fun a : Block=>pair (tally a.h) (tally a.b)
  have raw : Computes s ctx := p.second.second.computes.both q
  let vals := fun a : Block=>![a.h,a.b]
  have v (i : Fin 2) : Prints ctx (fun a=>tally (vals a i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
  let L := (Term.var 0 : Term 2).times (.var 1)
  let R := ((Term.var 0 : Term 2).plus (.constant 1)).times (.var 1)
  have low : Computes s (fun a=>tally (a.h*a.b)) := by
    apply (raw.then_ (term ctx (by decide:2 ≤ 252) vals v L).computes).congr
    intro a
    simp only [L,Term.times_value]
    rfl
  have high : Computes s (fun a=>tally ((a.h+1)*a.b)) := by
    apply (raw.then_ (term ctx (by decide:2 ≤ 252) vals v R).computes).congr
    intro a
    simp only [R,Term.times_value]
    rfl
  have clip₁ := ActualPascal.smaller (fst_ (fun a : Block=>tally a.n) (fun a=>tally (a.h*a.b))) (snd_ _ _)
  have clip₂ := ActualPascal.smaller (fst_ (fun a : Block=>tally a.n) (fun a=>tally ((a.h+1)*a.b))) (snd_ _ _)
  exact ((p.first.computes.both low).then_ clip₁.computes).both
    ((p.first.computes.both high).then_ clip₂.computes)

def Block.framed (a : Block) :=
  pair (tally a.n) (pair (tally a.lo) (tally a.hi))

theorem raw_mask (a : Block) :
    List.replicate a.lo false ++ tally (a.hi-a.lo) ++ List.replicate (a.n-a.hi) false = mask a.set := by
  obtain ⟨lo,hi⟩ := endpoints a
  apply List.ext_getElem
  · simp only [List.length_append,List.length_replicate,tally,mask,List.length_ofFn];omega
  · intro i hp hq
    have nn : i<a.n := by simpa [mask] using hq
    unfold mask
    rw [List.getElem_ofFn]
    have low : (List.replicate a.lo false).length=a.lo := by simp
    have middle : (tally (a.hi-a.lo)).length=a.hi-a.lo := by simp [tally]
    by_cases e:i<a.lo
    · rw [List.getElem_append_left (by simp only [List.length_append,List.length_replicate,middle];omega)]
      rw [List.getElem_append_left (by simpa using e),List.getElem_replicate]
      simp [Block.set,show ¬ (a.lo ≤ i) by omega]
    · by_cases q:i<a.hi
      · rw [List.getElem_append_left (by simp only [List.length_append,List.length_replicate,middle];omega)]
        rw [List.getElem_append_right (by simpa using (show a.lo ≤ i by omega))]
        simp [tally,Block.set,q,show a.lo ≤ i by omega]
      · rw [List.getElem_append_right (by simp only [List.length_append,List.length_replicate,middle];omega)]
        simp [Block.set,q]

theorem computes_block_mask : Computes Block.src (fun a=>mask a.set) := by
  let raw := copy Block.src
  have start : Computes Block.src Block.framed := raw.first.computes.both measured_ends
  let p := copy Block.framed
  let pre := p.second.first.then_ (substitute (fun a : Block=>tally a.lo) (fun _=>[false]))
  let post := (p.first.both p.second.second).then_ (difference (fun a : Block=>tally a.n) (fun a=>tally a.hi))
  let post0 := post.then_ (substitute _ (fun _=>[false]))
  let mid := (p.second.second.both p.second.first).then_ (difference (fun a : Block=>tally a.hi) (fun a=>tally a.lo))
  apply (start.then_ ((pre.append mid).append post0).computes).congr
  intro a
  have bits0 (k : Nat) : (tally k).flatMap (fun _=>[false])=List.replicate k false := by
    rw [←List.map_eq_flatMap]
    simp [tally]
  change ((tally a.lo).flatMap (fun _=>[false]) ++
    tally ((tally a.hi).length-(tally a.lo).length)) ++
    (tally ((tally a.n).length-(tally a.hi).length)).flatMap (fun _=>[false])=_
  rw [bits0,bits0]
  simpa only [show ∀k,(tally k).length=k from by intro k;simp [tally]] using raw_mask a
structure Site where
  b : Block
  ts : List (Finset (Fin b.n))

def Site.row (a : Site) : NativeIncidenceEnvelope.Row := ⟨a.b.n,a.ts⟩

/-- The row is received as its actual term frames. Its incidence
support and the balanced group boundaries are both produced. -/
def Site.raw (a : Site) := pair a.b.src (NativeSupportNormalize.records a.ts)
def Site.selected (a : Site) := NativeIncidenceEnvelope.scope a.ts ∩ a.b.set

private theorem mask_complement {n : Nat} (s : Finset (Fin n)) :
    (mask s).flatMap (fun b=>[!b])=mask (Finset.univ\s) := by
  rw [←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [mask]
  · intro i _ hi
    simp only [mask,List.getElem_map,List.getElem_ofFn,Finset.mem_sdiff,Finset.mem_univ,true_and]
    by_cases k : (⟨i,by simpa [mask] using hi⟩ : Fin n)∈s <;> simp [k]

theorem selected_mask : Computes Site.raw (fun a=>mask a.selected) := by
  let src := Site.raw
  let p := copy src
  have g := p.first.computes.then_ (computes_block_mask.reindex Site.b)
  have env := (p.first.first.both p.second).computes.then_
    (NativeIncidenceEnvelope.computes_scope.reindex Site.row)
  have c := (g.then_ (substitute (fun a : Site=>mask a.b.set) (fun b=>[!b])).computes).congr
    (fun a=>mask_complement a.b.set)
  have z : Prints src (fun a=>mask (∅ : Finset (Fin a.b.n))) := by
    apply (p.first.first.then_ (substitute (fun a : Site=>tally a.b.n) (fun _=>[false]))).congr
    intro a
    simp [tally,mask,List.ofFn_eq_map,←List.map_eq_flatMap]
  let job := fun a : Site=>NativeHighTerm.Term.mk a.b.n (Finset.univ\a.b.set) ∅
    (NativeIncidenceEnvelope.scope a.ts)
  have go := (c.both (z.computes.both env)).then_ (NativeHighTerm.exact_term.reindex job)
  let flag := fun a : Site=>decide (¬Disjoint (NativeIncidenceEnvelope.scope a.ts) (∅ : Finset (Fin a.b.n)))
  let out := fun a : Site=>mask (NativeIncidenceEnvelope.scope a.ts \ (Finset.univ\a.b.set))
  apply (go.then_ (dropOne flag out).computes).congr
  intro a
  unfold out Site.selected
  congr 1
  ext i
  simp [Finset.mem_sdiff]

private def hits (b : Bool) : List Bool := if b then [true] else []

private theorem popword (w : List Bool) : w.flatMap hits=tally (w.countP id) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [hits,tally,ih,List.replicate_succ]

theorem mask_card {n : Nat} (s : Finset (Fin n)) : (mask s).countP id=s.card := by
  let pred (i : Fin n) := decide (i∈s)
  let row := (List.finRange n).filter pred
  have h : row.toFinset=s := by
    change ((List.finRange n).filter pred).toFinset=s
    rw [List.toFinset_filter,List.toFinset_finRange]
    ext x
    simp [pred]
  have nd : row.Nodup := (List.nodup_finRange n).filter pred
  unfold mask
  rw [List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter]
  change row.length=s.card
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card h)

/-- Actual integer count of the row's incidences in one balanced
variable group, beside their physical selector. -/
theorem computes_row_group_count : Computes Site.raw (fun a=>pair (tally a.selected.card) (mask a.selected)) := by
  have size : Computes Site.raw (fun a=>tally a.selected.card) := by
    apply (selected_mask.then_ (substitute (fun a : Site=>mask a.selected) hits).computes).congr
    intro a
    rw [popword,mask_card]
  exact size.both selected_mask

theorem block_size (a : Block) : a.set.card=a.hi-a.lo := by
  rw [←mask_card,←raw_mask]
  simp [tally,List.countP_append,List.countP_replicate]

theorem block_bound (a : Block) : a.set.card ≤ a.b := by
  rw [block_size]
  unfold Block.hi Block.lo
  rw [Nat.succ_mul]
  cases Nat.le_total a.n (a.h*a.b) with
  | inl h => simp [min_eq_left h,min_eq_left (h.trans (Nat.le_add_right ..))]
  | inr h =>
    rw [min_eq_right h]
    have u := min_le_right a.n (a.h*a.b+a.b)
    omega

#print axioms block_size
#print axioms block_bound
#print axioms selected_mask
#print axioms computes_row_group_count
#print axioms endpoints
#print axioms measured_ends
#print axioms computes_block_mask
end SharpETH.Compact.NativeBalancedBlock





