import MonomialRestriction
import TinyDiff
import TinyCosts

/-! Close the byte-level restriction step: the original monomial mask
bank and actual S bits suffice to emit the smaller, ordered monomial
bank used by the tiny direct signed subset call. -/
noncomputable section
namespace SharpETH.Compact.RestrictionBridge
open Paper7
open NativePhysicalSlots NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def mask {w : ℕ} (A : Finset (Fin w)) : Fin w→Bool := fun i => decide (i∈A)

def order {w : ℕ} (A : Finset (Fin w)) : Fin (slots (mask A)).length ↪ Fin w :=
  ⟨physical (mask A),physical_inj _⟩

theorem covers {w : ℕ} (A : Finset (Fin w)) : Finset.univ.map (order A) = A := by
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact of_decide_eq_true (occupied (mask A) j)
  · intro h
    let j := ordinal (mask A) i (decide_eq_true h)
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,occupied_ordinal ..⟩

theorem count_selection {w : ℕ} (A : Finset (Fin w)) :
    (slots (mask A)).length = A.card := by
  calc
    _ = (Finset.univ.map (order A)).card := by simp
    _ = A.card := congrArg Finset.card (covers A)

private theorem indexed_rows {w : ℕ} (ts : List (Finset (Fin w))) :
    (List.range ts.length).map (fun i => ts[i]?.getD ∅) = ts := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [List.getElem?_eq_getElem hi]

theorem mono_bank {w : ℕ} (ts : List (Finset (Fin w))) (A : Finset (Fin w)) :
    (MonomialScan.query ts A).bank =
      ts.flatMap (fun T => List.ofFn (mask T) ++ [true]) := by
  unfold NativeDfsControl.Archive.Query.bank NativeMoment.blocks
  conv_rhs => rw [← indexed_rows ts]
  rw [List.flatMap_map]
  rfl

private theorem local_row {w : ℕ} (A T : Finset (Fin w)) :
    (slots (mask A)).map (mask T) = List.ofFn (mask (SliceTerms.localTerm (order A) T)) := by
  let ls := slots (mask A)
  apply List.ext_getElem
  · simp
  · intro j _ h
    have inside : j<ls.length := by simpa only [List.length_ofFn] using h
    simp only [List.getElem_map,List.getElem_ofFn,mask,SliceTerms.localTerm,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rfl

theorem projected_bank {w : ℕ} (ts : List (Finset (Fin w))) (A : Finset (Fin w)) :
    MonomialRestriction.answer (MonomialScan.query ts A) =
      (MonomialScan.query (SliceTerms.terms (order A) ts) ∅).bank := by
  classical
  have first : MonomialRestriction.answer (MonomialScan.query ts A) =
      ts.flatMap (fun T => if T⊆A then (slots (mask A)).map (mask T)++[true] else []) := by
    conv_rhs => rw [← indexed_rows ts]
    rw [List.flatMap_map]
    unfold MonomialRestriction.answer
    apply List.flatMap_congr
    intro j _
    change (if MonomialScan.inc (mask A) (mask (ts[j]?.getD ∅)) then _ else []) =
      (if ts[j]?.getD ∅ ⊆ A then _ else [])
    have ht : MonomialScan.inc (mask A) (mask (ts[j]?.getD ∅)) ↔ ts[j]?.getD ∅ ⊆ A := by
      simp only [MonomialScan.inc,mask,decide_eq_true_eq]
      rfl
    simp only [ht]
    rfl
  rw [first,mono_bank]
  clear first
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    by_cases h : T⊆A
    · simp [SliceTerms.terms,covers,h,local_row] at ih ⊢
      exact ih
    · simp [SliceTerms.terms,covers,h] at ih ⊢
      exact ih

def selected_tally (bs : List Bool) : List Bool := bs.flatMap (fun b => if b then [true] else [])

theorem actual_size_tally {w : ℕ} (A : Finset (Fin w)) :
    selected_tally (List.ofFn (mask A)) = tally (slots (mask A)).length := by
  unfold selected_tally tally
  rw [show List.ofFn (mask A) = (List.finRange w).map (mask A) from
    by simp [List.finRange];rfl, List.flatMap_map]
  let ls := List.finRange w
  change ls.flatMap (fun i => if mask A i then [true] else []) =
    List.replicate (ls.filter (mask A)).length true
  clear_value ls
  induction ls with
  | nil => rfl
  | cons i l ih =>
    cases hv : mask A i <;> simp [hv,ih,List.replicate_succ]

structure Job where
  w : ℕ
  terms : List (Finset (Fin w))
  selected : Finset (Fin w)
  p : ℕ
  d : ℕ
  Y : ℕ
  fits : terms.length≤Y

def Job.tiny (a : Job) : TinyCallback.Job :=
  ⟨(slots (mask a.selected)).length,a.p,a.d,a.Y,SliceTerms.terms (order a.selected) a.terms,
    (SliceTerms.local_terms_small _ _).trans a.fits⟩

def Job.tail (a : Job) : List Bool := pair (tally a.p)
  (pair (tally (a.d+1)) (pair (tally (a.Y+1)) a.tiny.bank))

def Job.source (a : Job) : List Bool := pair (MonomialScan.query a.terms a.selected).file a.tail

theorem prepares : Prints Job.source (fun a => a.tiny.tiny.source) := by
  let raw := copy Job.source
  let q := raw.first.first.then_ (substitute
    (fun a : Job => List.ofFn (mask a.selected)) (fun b => if b then [true] else []))
  have eq : Prints Job.source (fun a => tally a.tiny.q) :=
    q.congr (fun a => actual_size_tally a.selected)
  have tinyBank := raw.first.then_ (MonomialRestriction.lookup.reindex
    (fun a : Job => MonomialScan.query a.terms a.selected))
  have bank : Prints Job.source (fun a => a.tiny.monos) :=
    tinyBank.congr (fun a => projected_bank a.terms a.selected)
  let p := raw.second.first
  let ell := raw.second.second.first
  let table := raw.second.second.second
  exact eq.both (p.both (ell.both (p.both (ell.both (bank.both table)))))

#print axioms covers
#print axioms count_selection
#print axioms mono_bank
#print axioms projected_bank
#print axioms actual_size_tally
#print axioms prepares
open scoped BigOperators
open MainDifferences

theorem image_powerset {w : ℕ} (A : Finset (Fin w)) :
    A.powerset = ((Finset.univ : Finset (Fin (slots (mask A)).length)).powerset).map
      (Finset.mapEmbedding (order A)).toEmbedding := by
  let e := order A
  have es : (Finset.univ : Finset (Fin (slots (mask A)).length)).map e = A := covers A
  ext D
  simp only [Finset.mem_powerset,Finset.mem_map,RelEmbedding.coe_toEmbedding,Finset.mapEmbedding_apply]
  constructor
  · intro h
    refine ⟨SliceTerms.localTerm e D,Finset.subset_univ _,?_⟩
    ext i
    constructor
    · intro c
      obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp c
      exact eq ▸ (Finset.mem_filter.mp hj).2
    · intro hD
      have hA := h hD
      rw [←es] at hA
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hA
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hD⟩,eq⟩
  · rintro ⟨I,h,rfl⟩
    have hmap : I.map e ⊆ Finset.univ.map e := Finset.map_subset_map.mpr h
    simpa only [es] using hmap

theorem actual_original_diff (a : Job) :
    a.tiny.tiny.value a.tiny.entry = diff a.selected
      (fun T => trackJet a.p a.d (monomialCount a.terms T : ℤ)) := by
  rw [TinyDiff.actual_diff]
  unfold diff
  rw [image_powerset a.selected,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro D _
  let e := order a.selected
  have dh : ((Finset.univ \ D).map e) = a.selected \ D.map e := by
    rw [Finset.map_sdiff,show Finset.univ.map e=a.selected from covers a.selected]
  change (-1 : Jet a.p (a.d+1))^D.card *
      trackJet a.p a.d (monomialCount (SliceTerms.terms e a.terms) (Finset.univ \ D) : ℤ) =
    (-1 : Jet a.p (a.d+1))^(D.map e).card *
      trackJet a.p a.d (monomialCount a.terms (a.selected \ D.map e) : ℤ)
  rw [Finset.card_map,SliceTerms.local_monomialCount,dh]

#print axioms image_powerset
#print axioms actual_original_diff

def Job.out (a : Job) :=
  PermissionCoordinateInput.words a.p (a.d+1) (finiteReads a.p (a.d+1)
    (diff a.selected (fun T => trackJet a.p a.d (monomialCount a.terms T : ℤ))))

theorem exact_out (x : Job) : x.tiny.word = x.out := by
  unfold TinyCallback.Job.word Job.out
  rw [actual_original_diff]
  rfl

/-- From original monomial mask rows, physical S, and the shared
prepared track bank, one fixed ordinary machine computes the original
signed diff and meets both finite bounds on the same run. No restricted
descriptor, signed output or mask-dependent count is supplied. -/
theorem executed :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K k : ℕ,∀ x : Job,
      let P := K*(x.source.length+1)^k
      ∃ t ≤ (2^x.selected.card+1)*P,
        FileCall.Returns Z o (Fields.word x.source) (Fields.word x.out) t P := by
  obtain ⟨R,r,A,a,run⟩ := TinyCosts.uniform
  obtain ⟨H,h,sizes⟩ := prepares.size_bound
  have replay : Prints (fun x : Job => pair x.tiny.word x.source) Job.out :=
    ((copy (fun x : Job => pair x.tiny.word x.source)).first).congr exact_out
  obtain ⟨Z,o,C,c,wrapped⟩ := callback prepares replay R r
  let B := fun n => H*(n+1)^h
  let Tb := fun n => A*(B n+1)^a
  let Sb := fun n => C*(n+(B n+1)^2+1)^c
  have poly : PolyBound (fun n => Sb n+Tb n) := by
    dsimp only [Sb,Tb,B]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,fee⟩ := poly
  refine ⟨Z,o,K,k,?_⟩
  intro x
  let n := x.source.length
  let P := K*(n+1)^k
  let r_ := 2^x.selected.card+1
  have hsize : x.tiny.tiny.source.length≤B n := sizes x
  have word : x.tiny.word.length≤(B n+1)^2 :=
    (TinyCosts.word_size x.tiny).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hsize 1) 2)
  have space_ : A*(x.tiny.tiny.source.length+1)^a ≤ Tb n :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right hsize 1) a)
  have setup : C*(n+x.tiny.word.length+1)^c ≤ Sb n :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) c)
  obtain ⟨t,ht,native⟩ := run x.tiny
  have sel : x.tiny.q=x.selected.card := count_selection x.selected
  rw [sel] at ht
  have time_ : t≤r_*Tb n := ht.trans (Nat.mul_le_mul_left r_ space_)
  obtain ⟨u,hu,done_⟩ := wrapped x t _ native
  have budget := fee n
  change Sb n+Tb n≤P at budget
  refine ⟨u,?_,?_⟩
  · have big : C*(n+x.tiny.word.length+1)^c ≤ r_*Sb n :=
      setup.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have total := Nat.add_le_add big time_
    rw [←Nat.mul_add] at total
    exact hu.trans (total.trans (Nat.mul_le_mul_left r_ budget))
  · exact space_mono done_ ((Nat.add_le_add setup space_).trans budget)

#print axioms exact_out
#print axioms executed

end SharpETH.Compact.RestrictionBridge