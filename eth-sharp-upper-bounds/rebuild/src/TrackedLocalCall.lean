import MonomialScan

/-! The physical monomial count is immediately consumed by a second
actual file call for the tracked Jet. No count y or selected row is
supplied as advice. Count keys are bounded unary bit runs solely to
avoid charging big-integer conversion; payload coefficients remain
strictly binary p-bit words. The prepared bank producer and larger
subset loop are separate, unresolved tasks. -/
noncomputable section
namespace SharpETH.Compact.TrackedLocalCall
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts
open NativeDfsNetwork.Directory.Creation.Assemble NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainDifferences

def key (Y y : ℕ) : Fin (Y+1) → Bool := fun i => decide (i.val < y)

theorem key_eq (Y x y : ℕ) (hx : x≤Y) (hy : y≤Y) :
    key Y x=key Y y ↔ x=y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with lt | eq | gt
    · have hb := congrFun h (⟨x,by omega⟩ : Fin (Y+1))
      simp [key,lt] at hb
    · exact eq
    · have hb := congrFun h (⟨y,by omega⟩ : Fin (Y+1))
      simp [key,gt] at hb
  · rintro rfl
    rfl

theorem key_bytes (Y y : ℕ) (h : y≤Y) :
    List.ofFn (key Y y) = tally y ++ List.replicate (Y+1-y) false := by
  apply List.ext_getElem
  · simp [tally,Nat.add_sub_of_le (by omega : y≤Y+1)]
  · intro i hi hj
    simp only [List.getElem_ofFn,key]
    by_cases p : i<y
    · rw [List.getElem_append_left (by simpa only [tally,List.length_replicate] using p)]
      simp [tally,p]
    · rw [List.getElem_append_right (by simpa only [tally,List.length_replicate] using Nat.le_of_not_gt p)]
      simp [p]

abbrev Query := NativeDfsControl.Archive.Query

def archive (p d Y : ℕ) (y : Fin (Y+1)) : Query :=
  { (TrackedTable.archiveQuery p d Y y) with
    key := key Y y.val, label := fun j => key Y (j/((d+1)*p)) }

theorem bank_same (p d Y : ℕ) (x y : Fin (Y+1)) :
    (archive p d Y x).bank = (archive p d Y y).bank := rfl

theorem answer (p d Y : ℕ) (y : Fin (Y+1)) :
    (archive p d Y y).answer = TrackedTable.row p d y.val := by
  rw [← TrackedTable.lookup_answer p d Y y]
  let W := (d+1)*p
  change ((List.range ((Y+1)*W)).flatMap (archive p d Y y).hit) =
    (List.range ((Y+1)*W)).flatMap (TrackedTable.archiveQuery p d Y y).hit
  apply List.flatMap_congr
  intro j hj
  have pos : 0<W := by
    have m := List.mem_range.mp hj
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at m
    exact Nat.not_lt_zero _ m
  have bound : j/W≤Y := Nat.lt_succ_iff.mp
    ((Nat.div_lt_iff_lt_mul pos).mpr (List.mem_range.mp hj))
  have yy : y.val≤Y := Nat.lt_succ_iff.mp y.isLt
  change (if key Y y.val=key Y (j/W) then _ else []) =
    (if TrackedTable.key Y y.val=TrackedTable.key Y (j/W) then _ else [])
  by_cases h : y.val=j/W
  · rw [if_pos ((key_eq _ _ _ yy bound).mpr h),
      if_pos ((TrackedTable.key_eq_iff _ _ _ yy bound).mpr h)]
    rfl
  · rw [if_neg (fun e => h ((key_eq _ _ _ yy bound).mp e)),
      if_neg (fun e => h ((TrackedTable.key_eq_iff _ _ _ yy bound).mp e))]

private theorem zeroes : Prints id (fun w : List Bool => List.replicate w.length false) := by
  apply primitive _ _ (many source.size false)
  intro w
  exact many_ _ _ _ _ _ _ (Nat.le_succ w.length)

structure Job where
  w : ℕ
  terms : List (Finset (Fin w))
  support : Finset (Fin w)
  p : ℕ
  d : ℕ
  Y : ℕ
  fits : terms.length ≤ Y

def Job.ordinal (x : Job) := LocalTrackedLookup.index x.terms x.support x.fits
def Job.bank (x : Job) := (archive x.p x.d x.Y ⟨0,Nat.zero_lt_succ _⟩).bank
def Job.mono (x : Job) := (MonomialScan.query x.terms x.support).file
def Job.source (x : Job) := pair x.mono (pair (tally (x.Y+1)) x.bank)
def Job.retained (x : Job) := pair (tally x.ordinal.val) x.source

theorem measured : Prints Job.source Job.retained := by
  have pre := (copy Job.source).first.then_
    (MonomialScan.lookup.reindex (fun x : Job => MonomialScan.query x.terms x.support))
  have exact_ : Prints Job.source (fun x => tally x.ordinal.val) :=
    pre.congr (fun x => MonomialScan.exact_count x.terms x.support)
  exact exact_.concurrent

theorem prepared : Prints Job.retained
    (fun x => (archive x.p x.d x.Y x.ordinal).file) := by
  let raw := copy Job.retained
  let yy : Job → ℕ := fun x => x.ordinal.val
  let width : Job → ℕ := fun x => x.Y+1
  let nums : Job → Fin 2 → ℕ := fun x => ![width x,yy x]
  have args (i : Fin 2) : Prints Job.retained (fun x => tally (nums x i)) := by
    fin_cases i
    · exact raw.second.second.first
    · exact raw.first
  have gap : Prints Job.retained (fun x => tally (width x-yy x)) :=
    term Job.retained (by decide : 2 ≤ 252) nums args ((Term.var 0).minus (.var 1))
  have tail := gap.then_ (zeroes.reindex (fun x : Job => tally (width x-yy x)))
  have full : Prints Job.retained (fun x => List.ofFn (key x.Y x.ordinal.val)) := by
    apply (raw.first.append tail).congr
    intro x
    simp only [Function.comp_apply,tally,List.length_replicate]
    exact (key_bytes x.Y x.ordinal.val (Nat.lt_succ_iff.mp x.ordinal.isLt)).symm
  have team := full.both (raw.second.second.second)
  apply team.congr
  intro x
  unfold NativeDfsControl.Archive.Query.file
  rw [← bank_same x.p x.d x.Y ⟨0,Nat.zero_lt_succ _⟩ x.ordinal]
  rfl

theorem literal_entries : Prints Job.source
    (fun x => PermissionCoordinateInput.words x.p (x.d+1)
      (finiteReads x.p (x.d+1) (trackJet x.p x.d (monomialCount x.terms x.support : ℤ)))) := by
  let use := NativeDfsControl.Archive.lookup.reindex
    (fun x:Job => archive x.p x.d x.Y x.ordinal)
  apply (measured.then_ (prepared.then_ use)).congr
  intro x
  change (archive x.p x.d x.Y x.ordinal).answer = _
  rw [answer,TrackedTable.row_exact]
  rfl

theorem local_entry_file : ∃ D : Decider,∃ o : Fin D.k,∃ C e : ℕ,∀ x : Job,
    ∃ t≤C*(x.source.length+1)^e,
      FileCall.Returns D o (Fields.word x.source)
        (Fields.word (PermissionCoordinateInput.words x.p (x.d+1)
          (finiteReads x.p (x.d+1) (trackJet x.p x.d (monomialCount x.terms x.support : ℤ))))) t t :=
  literal_entries.returns

#print axioms key_eq
#print axioms key_bytes
#print axioms bank_same
#print axioms answer
#print axioms measured
#print axioms prepared
#print axioms literal_entries
#print axioms local_entry_file
open NativeDfsLeaf in
theorem source_extent (x : Job) :
    x.source.length =
      2*(2*x.w + x.terms.length*(x.w+1)+1) + 2*(x.Y+1) +
        (x.Y+1)*((x.d+1)*x.p)*(x.Y+2)+2 := by
  rw [Job.source,Product.pair_size,Product.pair_size,Job.mono,
    MonomialScan.source_extent,Job.bank,NativeDfsControl.Archive.bank_size]
  simp only [archive,TrackedTable.archiveQuery,tally,List.length_replicate,Nat.add_assoc]

theorem source_poly (x : Job) (B : ℕ) (hw : x.w ≤ B) (hd : x.d ≤ B)
    (hY : x.Y ≤ B) (hp : x.p ≤ B+1) : x.source.length ≤ 14*(B+1)^4 := by
  let L := B+1
  have hLp : 0 < L := Nat.succ_pos _
  have hL4 : L ≤ L^4 := by
    calc
      L = L*1 := by simp
      _ ≤ L*L^3 := Nat.mul_le_mul_left L (Nat.pow_pos hLp)
      _ = L^4 := by ring
  have hL2 : L*L ≤ L^4 := by
    calc
      L*L = L*L*1 := by simp
      _ ≤ L*L*L^2 := Nat.mul_le_mul_left _ (Nat.pow_pos hLp)
      _ = L^4 := by ring
  have hRecord : x.terms.length*(x.w+1) ≤ L*L :=
    Nat.mul_le_mul ((x.fits.trans hY).trans (Nat.le_succ _)) (Nat.succ_le_succ hw)
  have hK : x.Y+2 ≤ 2*L := by omega
  have hBank : (x.Y+1)*((x.d+1)*x.p)*(x.Y+2) ≤ 2*L^4 := by
    calc
      _ ≤ L*(L*L)*(2*L) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.succ_le_succ hY) (Nat.mul_le_mul (Nat.succ_le_succ hd) hp)) hK
      _ = 2*L^4 := by ring
  rw [source_extent]
  change _ ≤ 14*L^4
  have hwL : x.w ≤ L := hw.trans (Nat.le_succ _)
  have hYL : x.Y+1≤L := Nat.succ_le_succ hY
  omega

theorem local_entry_file_poly : ∃ D : Decider,∃ o : Fin D.k,∃ C e : ℕ,
    ∀ (x : Job) (B : ℕ), x.w≤B → x.d≤B → x.Y≤B → x.p≤B+1 →
    ∃ t≤C*(14*(B+1)^4+1)^e,
      FileCall.Returns D o (Fields.word x.source)
        (Fields.word (PermissionCoordinateInput.words x.p (x.d+1)
          (finiteReads x.p (x.d+1) (trackJet x.p x.d (monomialCount x.terms x.support : ℤ))))) t t := by
  obtain ⟨D,o,C,e,h⟩ := local_entry_file
  refine ⟨D,o,C,e,?_⟩
  intro x B hw hd hy hp
  obtain ⟨t,ht,good⟩ := h x
  have bound := Nat.add_le_add_right (source_poly x B hw hd hy hp) 1
  exact ⟨t,ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left bound e)),good⟩

#print axioms source_extent
#print axioms source_poly
#print axioms local_entry_file_poly

end SharpETH.Compact.TrackedLocalCall