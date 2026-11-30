import RaggedRecordReader
import NativeProducerAssembly
import PhysicalWordEquality
import Mathlib.Data.List.Dedup

/-! Exact Mathlib List.dedup keeps the last occurrence. No change to the
existing layout/dictionary order is made. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files

theorem last_occurrence_regression (a b : Word) (h : a≠b) :
    [a,b,a].dedup = [b,a] := by
  simp [h,Ne.symm h]

private theorem ifZeroComputes {I : Type} {s a y z : I → Word}
    (test : Computes s a) (yes : Computes s y) (no : Computes s z) :
    Computes s (fun i=>if (a i).length=0 then y i else z i) := by
  let p := copy (fun i=>pair (a i) (pair (y i) (z i)))
  exact (test.both (yes.both no)).then_ (p.first.ifEmpty p.second.first p.second.second).computes

structure LaterQuery where
  keys : List Word
  i : Fin keys.length
  key : Word

def LaterQuery.context (a : LaterQuery) := pair (serial a.keys) (pair (tally a.i.val) a.key)
def LaterQuery.source (a : LaterQuery) := pair a.context (tally a.keys.length)

def LaterQuery.hit (a : LaterQuery) (j : Nat) : Word :=
  if h:j<a.keys.length then
    if a.i.val<j ∧ a.keys.get ⟨j,h⟩=a.key then [true] else []
  else []

def LaterQuery.hits (a : LaterQuery) : Word :=
  NativeDfsBatch.collected a.hit a.keys.length

theorem later_test :
    Computes LaterQuery.source LaterQuery.hits := by
  apply collect_rows LaterQuery.context (fun a=>a.keys.length) LaterQuery.hit (fun a=>(Nat.zero_le _).trans_lt a.i.isLt)
  let I := Σ a : LaterQuery, Fin a.keys.length
  let s : I → Word := fun z=>pair z.1.context (tally z.2.val)
  let p := copy s
  have numeral := (p.first.first.both p.second).computes.then_
    (read_serial.reindex (fun z : I=> ⟨z.1.keys,z.2⟩))
  have eqword := (numeral.both p.first.second.second.computes).then_
    ((physical_word_equality (fun z : I=>z.1.keys.get z.2) (fun z=>z.1.key)).computes)
  have ltword := (p.second.both p.first.second.first).then_
    (difference (fun z : I=>tally z.2.val) (fun z=>tally z.1.i.val))
  apply (ifZeroComputes ltword.computes (constant s []).computes eqword).congr
  rintro ⟨a,⟨j,hj⟩⟩
  simp only [LaterQuery.hit,dif_pos hj,tally,List.length_replicate]
  by_cases q : a.i.val<j
  · have h0 : j-a.i.val≠0 := by omega
    simp [h0,q]
  · have h0 : j-a.i.val=0 := by omega
    simp [h0,q]

theorem later_empty_iff (a : LaterQuery) :
    a.hits.length=0 ↔ a.key ∉ a.keys.drop (a.i.val+1) := by
  have mem_iff : a.key ∈ a.keys.drop (a.i.val+1) ↔
      ∃ j : Fin a.keys.length, a.i.val<j.val ∧ a.keys.get j=a.key := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨j,hj,e⟩
      have h := hj
      rw [List.length_drop] at h
      have jl : a.i.val+1+j<a.keys.length := by omega
      exact ⟨⟨a.i.val+1+j,jl⟩,by change a.i.val<a.i.val+1+j; omega,by
        simpa only [List.get_eq_getElem,List.getElem_drop] using e⟩
    · rintro ⟨⟨j,hj⟩,lt,e⟩
      change a.i.val<j at lt
      have h : j-(a.i.val+1)<(a.keys.drop (a.i.val+1)).length := by
        rw [List.length_drop]
        omega
      refine ⟨j-(a.i.val+1),h,?_⟩
      rw [List.getElem_drop]
      have i0 : a.i.val+1+(j-(a.i.val+1))=j := by omega
      simpa only [i0,List.get_eq_getElem] using e
  rw [mem_iff]
  unfold LaterQuery.hits NativeDfsBatch.collected
  rw [List.length_eq_zero_iff]
  constructor
  · intro h
    rintro ⟨⟨j,hj⟩,lt,e⟩
    have ht : true ∈ (List.range a.keys.length).flatMap a.hit :=
      List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,by
        have cand : a.i.val<j ∧ a.keys.get ⟨j,hj⟩=a.key := ⟨lt,e⟩
        rw [LaterQuery.hit,dif_pos hj,if_pos cand]
        exact List.mem_cons_self⟩
    rw [h] at ht
    exact List.not_mem_nil ht
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hb
    have jv := List.mem_range.mp hj
    have nop : ¬ (a.i.val<j ∧ a.keys.get ⟨j,jv⟩=a.key) := fun h0=>h ⟨⟨j,jv⟩,h0⟩
    rw [LaterQuery.hit,dif_pos jv,if_neg nop] at hx
    exact List.not_mem_nil hx

def keepLast (keys : List Word) (j : Nat) : Word :=
  if h:j<keys.length then
    let key := keys.get ⟨j,h⟩
    if key ∈ keys.drop (j+1) then [] else pair key []
  else []

theorem collected_keepLast (keys : List Word) :
    NativeDfsBatch.collected (keepLast keys) keys.length = serial keys.dedup := by
  induction keys with
  | nil => rfl
  | cons a l ih =>
    unfold NativeDfsBatch.collected at *
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have ht : ((List.range l.length).flatMap (fun j=>keepLast (a::l) j.succ))
        = (List.range l.length).flatMap (keepLast l) := by
      apply List.flatMap_congr
      intro j hj
      have hl := List.mem_range.mp hj
      simp [keepLast,hl,List.get_eq_getElem,Nat.succ_eq_add_one,Nat.add_assoc]
    rw [ht,ih,List.dedup_cons]
    by_cases h : a∈l
    · simp [keepLast,h]
    · simp [keepLast,h,serial,SharpUpper.Canonical.serial,
        SharpUpper.Canonical.pair,SharpUpper.Canonical.unary,SharpUpper.Canonical.tally,
        pair,Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
        Paper7.CircuitLanguages.Fields.unary,List.append_assoc]

structure DictionaryInput where
  keys : List Word
  nonempty : 0<keys.length

def DictionaryInput.context (a : DictionaryInput) := pair (serial a.keys) (tally a.keys.length)
def DictionaryInput.source (a : DictionaryInput) := pair a.context (tally a.keys.length)

theorem exact_dictionary :
    Computes DictionaryInput.source (fun a=>serial a.keys.dedup) := by
  apply (collect_rows DictionaryInput.context (fun a=>a.keys.length) (fun a=>keepLast a.keys)
    (fun a=>a.nonempty) ?_).congr (fun a=>collected_keepLast a.keys)
  let I := Σ a : DictionaryInput, Fin a.keys.length
  let src : I → Word := fun a=>pair a.1.context (tally a.2.val)
  let p := copy src
  let query : I → LaterQuery := fun a=>⟨a.1.keys,a.2,a.1.keys.get a.2⟩
  have getKey := (p.first.first.both p.second).computes.then_
    (read_serial.reindex (fun a : I=>⟨a.1.keys,a.2⟩))
  have input := (p.first.first.computes.both (p.second.computes.both getKey)).both
    p.first.second.computes
  have duplicate := input.then_ (later_test.reindex query)
  have emit := getKey.both (constant src []).computes
  apply (ifZeroComputes duplicate emit (constant src []).computes).congr
  intro a
  change (if (query a).hits.length=0 then pair (a.1.keys.get a.2) [] else [])
     = keepLast a.1.keys a.2.val
  rw [keepLast,dif_pos a.2.isLt]
  by_cases h : (query a).key ∈ (query a).keys.drop ((query a).i.val+1)
  · rw [if_neg (fun hz=>(later_empty_iff (query a)).mp hz h)]
    exact (if_pos h).symm
  · rw [if_pos ((later_empty_iff (query a)).mpr h)]
    exact (if_neg h).symm

#print axioms collected_keepLast
#print axioms exact_dictionary
#print axioms last_occurrence_regression
#print axioms later_test
#print axioms later_empty_iff
end
end SharpETH.Fixed.Producer

