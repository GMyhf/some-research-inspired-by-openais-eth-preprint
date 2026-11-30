import SharpFlowerBitmapStage

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure BitmapInput (k : ℕ) where
  slots : ℕ
  rows : List (Finset (Fin slots))
  pos : 0<rows.length

namespace BitmapInput
variable {k : ℕ}
def cap (x : BitmapInput k) := (x.slots+1)^k
theorem cap_pos (x : BitmapInput k) : 0<x.cap := Nat.pow_pos (by omega)
def bit (x : BitmapInput k) (j : ℕ) : Bool := decide (heart k ⟨j,x.slots⟩∈x.rows)
def writtenBits (x : BitmapInput k) (j : ℕ) : Word := (List.range j).map (x.bit)
def retained (x : BitmapInput k) : Word := pair (tally x.cap) (pair (tally x.slots) (records x.rows))
def state (x : BitmapInput k) (j : ℕ) : Word := pair (tally j) (pair x.retained (x.writtenBits j))
def stage (x : BitmapInput k) (j : ℕ) (h : j<x.cap) : BitmapStage k :=
  ⟨⟨⟨j,x.slots⟩,h,x.rows,x.pos⟩,x.writtenBits j⟩

theorem stage_exact (x : BitmapInput k) (j : ℕ) (h : j<x.cap) :
    (x.stage j h).input=false::x.state j ∧
    (x.stage j h).output=decide (x.cap≤j+1)::x.state (j+1) := by
  refine ⟨rfl,?_⟩
  have s : x.writtenBits (j+1)=x.writtenBits j++[x.bit j] := by
    simp [writtenBits,List.range_succ]
  change decide (x.cap≤j+1)::pair (tally (j+1)) (pair x.retained (x.writtenBits j++[x.bit j]))=_
  rw [←s]
  rfl

/-- Pointwise exactly the intended full radix membership vector. This
includes different ranks decoding to the same underlying compact row. -/
theorem exact_bitmap (x : BitmapInput k) :
    x.writtenBits x.cap = List.ofFn (fun j : Fin x.cap =>
      decide ((Finset.univ.filter (fun i : Fin x.slots =>
        ∃ p : Fin k, (finFunctionFinEquiv.symm j p : Fin (x.slots+1))=i.castSucc))∈x.rows)) := by
  apply List.ext_getElem
  · simp [writtenBits]
  · intro j h h'
    have p : j<x.cap := by simpa [writtenBits] using h
    have r := equivalent_heart k ⟨j,x.slots⟩ p
    simp only [writtenBits,List.getElem_map,List.getElem_ofFn,bit]
    rw [List.getElem_range,r]

theorem exact_length (x : BitmapInput k) : (x.writtenBits x.cap).length=x.cap := by
  simp [writtenBits]

end BitmapInput

/-- Ordinary full bitmap producer. Physically emits all Q lanes in
source ordinal order; no least-representative guard is involved. -/
theorem actual_full_bitmap (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K e : ℕ, ∃ T W : BitmapInput k→ℕ→ℕ,
      ∀ x : BitmapInput k,
      let F := K*((x.state 0).length+(x.state x.cap).length+1)^e
      ∃ t≤F+spent x.state (T x) x.cap,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state x.cap)) t
          (max F (spaceAt x.state (W x) x.cap)) := by
  classical
  obtain ⟨D,d,v,u,go⟩ := BitmapStage.actual_bitmap_step k
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  refine ⟨Z,o,K,e,
    fun x j=>if h:j<x.cap then v (x.stage j h) else 0,
    fun x j=>if h:j<x.cap then u (x.stage j h) else 0,?_⟩
  intro x
  have one (j : ℕ) (h:j<x.cap) : ∃ t≤v (x.stage j h),
      FileCall.Returns D d (Fields.word (false::x.state j))
        (Fields.word (decide (x.cap≤j+1)::x.state (j+1))) t (u (x.stage j h)) := by
    obtain ⟨t,ht,ret⟩ := go (x.stage j h)
    rw [(x.stage_exact j h).1,(x.stage_exact j h).2] at ret
    exact ⟨t,ht,ret⟩
  let step j := if h:j<x.cap then (one j h).choose else 0
  let rad j := if h:j<x.cap then u (x.stage j h) else 0
  have r : Runs D d x.cap x.state step rad (fun j=>decide (x.cap≤j)) := by
    refine ⟨by simp [x.cap_pos.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [step,rad,dif_pos h] using (one j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ x.cap x.state step rad _ r
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  simpa only [step,dif_pos h] using (one j h).choose_spec.1

def BitmapInput.compact {k : ℕ} (x : BitmapInput k) : Word := pair (tally x.slots) (records x.rows)

theorem bitmap_boot (k : ℕ) :
    Prints (BitmapInput.compact (k:=k)) (fun x=>x.state 0) := by
  let s := BitmapInput.compact (k:=k)
  have identity_ := copy s
  have pos := (actual_initial_position k).reindex
    (fun x : BitmapInput k => (x.slots,records x.rows))
  have cap : Prints s (fun x=>tally x.cap) := pos.second.second.first
  exact (constant s (tally 0)).both ((cap.both identity_).both (constant s []))

theorem bitmap_projection (k : ℕ) :
    Prints (fun x : BitmapInput k=>pair (x.state x.cap) x.compact) (fun x=>x.writtenBits x.cap) := by
  have s : Prints (fun x : BitmapInput k=>pair (x.state x.cap) x.compact)
      (fun x=>x.state x.cap) := fst_ _ _
  exact s.second.second

/-- Emit precisely the Q-bit bitmap from measured compact rows and literal
count, not a tagged cursor. Output framing and accumulated tape cost are
charged in the same ordinary run. -/
theorem actual_bitmap_from_rows (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c K e : ℕ, ∃ T W : BitmapInput k→ℕ→ℕ,
      ∀ x : BitmapInput k,
      let P := C*(x.compact.length+(x.state x.cap).length+1)^c
      let F := K*((x.state 0).length+(x.state x.cap).length+1)^e
      ∃ t≤P+F+spent x.state (T x) x.cap,
        FileCall.Returns Z o (Fields.word x.compact) (Fields.word (x.writtenBits x.cap)) t
          (P+max F (spaceAt x.state (W x) x.cap)) := by
  obtain ⟨D,d,K,e,T,W,go⟩ := actual_full_bitmap k
  obtain ⟨Z,o,C,c,run_⟩ := callback (bitmap_boot k) (bitmap_projection k) D d
  refine ⟨Z,o,C,c,K,e,T,W,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := go x
  obtain ⟨u,hu,out⟩ := run_ x t _ ret
  exact ⟨u,by omega,out⟩

#print axioms actual_bitmap_from_rows
#print axioms actual_full_bitmap
#print axioms BitmapInput.exact_bitmap
end ETHSharpOuter.SparseDfs.Flower



