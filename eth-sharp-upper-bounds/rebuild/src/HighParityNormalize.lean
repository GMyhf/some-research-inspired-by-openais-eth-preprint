import HighSerialTranscode
import NativeSupportParity

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open SharpUpper.Canonical (encodeList serial)
open SharpETH.Compact
open NativeHighTerm (mask)
open NativeSupportNormalize (records)
open NativeSupportParity (stable)
set_option warningAsError true
set_option autoImplicit false

def normRow {n : ℕ} (r : List (Finset (Fin n))) := stable r [] r

def rowInput (s : Σ n : ℕ, List (Finset (Fin n))) := records s.2
def rowOutput (s : Σ n : ℕ, List (Finset (Fin n))) := records (normRow s.2)

/-- Actual support normalization once per transmitted raw parity row.
A nonempty row carries its n in its first physical support mask.
An empty row has no terms to normalize and uses the exact empty map. -/
theorem prepare_norm_row : Computes rowInput rowOutput := by
  let job := fun s : Σ n : ℕ, List (Finset (Fin n)) =>
    if s.2.isEmpty then NativeSupportNormalize.Job.mk 0 []
    else NativeSupportNormalize.Job.mk s.1 s.2
  let head := fun s : Σ n : ℕ, List (Finset (Fin n)) =>
    if s.2.isEmpty then [] else mask (s.2.headD ∅)
  let rest := fun s : Σ n : ℕ, List (Finset (Fin n))=>records s.2.tail
  let p := copy rowInput
  have a : Prints rowInput (fun s=>pair (head s) (rest s)) := by
    apply (p.ifEmpty (constant rowInput (pair [] [])) p).congr
    intro ⟨n,r⟩
    change (if (records r).length=0 then pair [] [] else records r)=_

    cases r with
    | nil => rfl
    | cons t ts =>
      have h : (records (t::ts)).length ≠ 0 := by
        rw [NativeSupportNormalize.records_cons,exact_pair_length]
        omega
      rw [if_neg h,NativeSupportNormalize.records_cons]
      rfl
  have b : Prints rowInput (fun s=> (job s).input) := by
    apply (a.first.length_.both p).congr
    intro ⟨n,r⟩
    cases r with
    | nil => rfl
    | cons t ts => simp [job,head,rowInput,NativeSupportNormalize.Job.input,mask]
  apply (b.computes.then_ (NativeSupportParity.actual_stable.reindex job)).congr
  intro ⟨n,r⟩
  cases r with
  | nil => rfl
  | cons t ts => rfl

def normalizedQuery (q : NativeIncidenceEnvelope.Query) : NativeIncidenceEnvelope.Query :=
  ⟨q.n,q.rows.map normRow⟩

theorem normalize_query :
    Computes NativeIncidenceEnvelope.Query.input (fun q=>(normalizedQuery q).input) := by
  let rowsIn := fun a : NativeIncidenceEnvelope.Query=>
    a.rows.map (fun r=>(⟨a.n,r⟩ : Σ n : ℕ, List (Finset (Fin n))))
  let fold := (serial_to_ragged ⟨0,[]⟩ rowInput rowInput (copy rowInput).computes).reindex rowsIn
  let encode := fun q : NativeIncidenceEnvelope.Query=>encodeList rowInput (rowsIn q)
  have rf : (fun a : NativeIncidenceEnvelope.Query=>serial ((rowsIn a).map rowInput)) =
    (fun a=>NativeIncidenceEnvelope.rowFrames a.rows) := by
    funext a
    simp [rowsIn,rowInput,NativeIncidenceEnvelope.rowFrames,List.map_map,Function.comp_def]
  have toRagged : Computes (fun q : NativeIncidenceEnvelope.Query=>NativeIncidenceEnvelope.rowFrames q.rows) encode := by
    rw [← rf]
    exact fold
  let normalize := (SharpUpper.Canonical.Loop.computes_serial_map ⟨0,[]⟩
    rowInput rowOutput prepare_norm_row).reindex rowsIn
  have same : Computes encode (fun q=>NativeIncidenceEnvelope.rowFrames (normalizedQuery q).rows) := by
    apply normalize.congr
    intro q
    simp [rowsIn,rowOutput,normalizedQuery,NativeIncidenceEnvelope.rowFrames,List.map_map,Function.comp_def]
  let p := copy NativeIncidenceEnvelope.Query.input
  exact p.first.computes.both ((p.second.computes.then_ toRagged).then_ same)

theorem row_normalized_parity {n : ℕ} (r : List (Finset (Fin n))) (A : Finset (Fin n)) :
    HighSubstitute.residue (normRow r) A = HighSubstitute.residue r A :=
  NativeSupportParity.stable_parity r A

theorem source_preserved (q : NativeIncidenceEnvelope.Query) (H : Finset (Fin q.n)) :
    (Query.mk q.n H (normalizedQuery q).rows).sourceCount =
    (Query.mk q.n H q.rows).sourceCount := by
  classical
  unfold Query.sourceCount
  apply Finset.sum_congr rfl
  intro A _
  simp only [sourceIndicator,normalizedQuery,List.all_map,Function.comp_def,row_normalized_parity]

#print axioms prepare_norm_row
#print axioms normalize_query
#print axioms row_normalized_parity
#print axioms source_preserved
end SharpETH.HighLaunch
