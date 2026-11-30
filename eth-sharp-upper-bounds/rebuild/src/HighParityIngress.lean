import HighScopeFlags
import HighSerialTranscode
import HighBranchNumber
import HighRankMachineFrame

namespace SharpETH.HighLaunch
open scoped BigOperators
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open SharpUpper.Canonical (encodeList serial)
open SharpETH.Compact
open NativeHighTerm (mask)
open NativeIncidenceEnvelope (scope)
open SharpETH.Compact.CanonicalDegrees.Cutoff (ceilRatio ceilRatio_index)
set_option autoImplicit false
set_option warningAsError true

structure Ingress where
  q : NativeIncidenceEnvelope.Query
  nz : 0 < q.n
  k : ℕ

def Ingress.source (a : Ingress) := pair (tally a.k) a.q.input
def Ingress.scopes (a : Ingress) := a.q.rows.map (fun r=>mask (scope r))
def Ingress.column (a : Ingress) (v : Fin a.q.n) :=
  (a.q.rows.filter (fun r=>decide (v∈scope r))).length
def Ingress.sjob (a : Ingress) : ScopeJob := ⟨a.q.n,a.nz,a.scopes⟩
def Ingress.cutJob (a : Ingress) : CutJob := ⟨a.sjob,a.k⟩
def Ingress.high (a : Ingress) : Finset (Fin a.q.n) :=
  Finset.univ.filter (fun v=>a.cutJob.cut < a.column v)
def Ingress.launch (a : Ingress) : Query := ⟨a.q.n,a.high,a.q.rows⟩

theorem scope_column (a : Ingress) (v : Fin a.q.n) :
    degree a.scopes v.val = a.column v := by
  have bits (r : List (Finset (Fin a.q.n))) :
      bitAt (mask (scope r)) v.val = decide (v∈scope r) := by
    have len : v.val < (mask (scope r)).length := by simp [mask]
    rw [bitAt_in _ ⟨v.val,len⟩]
    simp [mask]
  simp [Ingress.scopes,Ingress.column,degree,List.map_map,Function.comp_def,bits,
    List.countP_eq_length_filter,List.filter_map]

private theorem finRangeVals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h j
    simp

private theorem sumFinite {n : ℕ} (f : Fin n→ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]
    
theorem scope_total (a : Ingress) :
    a.cutJob.toScopeJob.total = ∑ v : Fin a.q.n, a.column v := by
  change ((List.range a.q.n).map (degree a.scopes)).sum = _
  have eq : (List.range a.q.n).map (degree a.scopes) = List.ofFn a.column := by
    rw [List.ofFn_eq_map]
    have ranges : (List.finRange a.q.n).map Fin.val = List.range a.q.n := finRangeVals _
    rw [← ranges,List.map_map]
    exact List.map_congr_left (fun v _=>scope_column a v)
  rw [eq]
  exact sumFinite _

theorem flag_word (a : Ingress) :
    a.cutJob.flags = List.ofFn (flags a.launch) := by
  unfold CutJob.flags
  change (List.range a.q.n).map (fun v=>decide (a.cutJob.cut < degree a.scopes v)) = _
  rw [List.ofFn_eq_map]
  have ranges : (List.finRange a.q.n).map Fin.val = List.range a.q.n := finRangeVals _
  rw [← ranges,List.map_map]
  apply List.map_congr_left
  intro v _
  simp [flags,Ingress.launch,Ingress.high,scope_column]

private theorem encode_map {α β : Type} (f : α→β) (enc : β→Word) (xs : List α) :
    encodeList enc (xs.map f) = encodeList (fun a=>enc (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, encodeList,ih]

private theorem scope_words : Computes (fun a : Ingress=>a.q.out) (fun a=>scopesFile a.scopes) := by
  let src :=  fun a : Ingress=>a.q.out
  -- Reindex a width-indexed family into one physical converter.
  let site := fun r : Σ n : ℕ, List (Finset (Fin n))=>NativeIncidenceEnvelope.decorate r.2
  let result := fun r : Σ n : ℕ, List (Finset (Fin n))=>mask (scope r.2)
  have bit : Computes site result := (copy site).first.computes
  let rows := fun u : Ingress=>u.q.rows.map (fun r=>(⟨u.q.n,r⟩ : Σ n : ℕ, List (Finset (Fin n))))
  have conv : Computes (fun u=>serial ((rows u).map site))
      (fun u=>encodeList result (rows u)) :=
    (serial_to_ragged ⟨0,[]⟩ site result bit).reindex rows
  have same : (fun u : Ingress=>serial ((rows u).map site)) =
      (fun u=>serial (u.q.rows.map NativeIncidenceEnvelope.decorate)) := by
    funext u
    simp [rows,site,List.map_map,Function.comp_def]
  rw [same] at conv
  apply ((copy src).second.computes.then_ conv).congr
  intro u
  simp [rows,result,scopesFile,Ingress.scopes,encode_map]

private theorem original_row_frames :
    Computes (fun q : NativeIncidenceEnvelope.Query=>q.input)
      (fun q=>encodeList (encodeList mask) q.rows) := by
  let term := fun s : Σ n : ℕ, Finset (Fin n)=>mask s.2
  let tvalue : Computes term term := (copy term).computes
  let termRows := fun r : Σ n : ℕ, List (Finset (Fin n))=>
    r.2.map (fun S=>(⟨r.1,S⟩ : Σ n : ℕ, Finset (Fin n)))
  let terms := (serial_to_ragged ⟨0,∅⟩ term term tvalue).reindex termRows
  let row := fun s : Σ n : ℕ, List (Finset (Fin n))=>NativeSupportNormalize.records s.2
  let newRow := fun s : Σ n : ℕ, List (Finset (Fin n))=>encodeList mask s.2
  have termReplay : Computes row newRow := by
    simpa [termRows,term,row,newRow,NativeSupportNormalize.records,List.map_map,Function.comp_def,encode_map] using terms
  let allRows := fun a : NativeIncidenceEnvelope.Query=>
    a.rows.map (fun r=>(⟨a.n,r⟩ : Σ n : ℕ, List (Finset (Fin n))))
  have conv : Computes (fun a=>serial ((allRows a).map row))
      (fun a=>encodeList newRow (allRows a)) :=
    (serial_to_ragged ⟨0,[]⟩ row newRow termReplay).reindex allRows
  have eq : (fun a : NativeIncidenceEnvelope.Query=>serial ((allRows a).map row)) =
      (fun a=>NativeIncidenceEnvelope.rowFrames a.rows) := by
    funext a
    simp [allRows,row,NativeIncidenceEnvelope.rowFrames,List.map_map,Function.comp_def]
  rw [eq] at conv
  apply ((copy NativeIncidenceEnvelope.Query.input).second.computes.then_ conv).congr
  intro a
  simp [allRows,newRow,encode_map]

/-- Input is the actual normalized parity-query register, with one measured
scheduler-scale field. Preserve every transmitted term and original slot. -/
theorem actual_parity_static : Computes Ingress.source (fun a=>a.launch.static) := by
  let raw := copy Ingress.source
  have decorate := raw.second.computes.then_ (NativeIncidenceEnvelope.computes_query_incidence.reindex Ingress.q)
  have words := decorate.then_ scope_words
  have n : Prints Ingress.source (fun a=>tally a.q.n) := raw.second.first
  have arg : Computes Ingress.source (fun a=>a.cutJob.src) := raw.first.computes.both (n.computes.both words)
  have high := (arg.then_ (actual_flags.reindex Ingress.cutJob)).congr flag_word
  have rows := raw.second.computes.then_ (original_row_frames.reindex Ingress.q)
  exact high.both rows

theorem cutoff_budget (a : Ingress) (hk : 0 < a.k) :
    callSites a.high.card ≤ 2^(a.q.n/a.k) := by
  have mean : (∑ v : Fin a.q.n, a.column v) ≤ max 1 (ceilRatio a.sjob.total a.q.n)*a.q.n := by
    rw [← scope_total]
    have le : a.sjob.total ≤ a.q.n*ceilRatio a.sjob.total a.q.n := by
      exact Nat.le_of_not_gt (fun h=>(Nat.lt_irrefl _) ((ceilRatio_index a.nz).mpr h))
    rw [Nat.mul_comm]
    exact le.trans (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
  exact high_calls_bound a.launch a.column _ a.k (by omega) hk mean rfl

#print axioms scope_column
#print axioms scope_total
#print axioms flag_word
#print axioms scope_words
#print axioms original_row_frames
#print axioms actual_parity_static
#print axioms cutoff_budget
end SharpETH.HighLaunch
