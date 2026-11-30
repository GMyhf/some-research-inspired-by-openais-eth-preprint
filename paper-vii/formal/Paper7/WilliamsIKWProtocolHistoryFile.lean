import Paper7.WilliamsIKWUniversal
import Paper7.WilliamsLexValidity

/-! A single ordinary polynomial-time verifier of a fully written history and
one addressed bit. Only the issue time, source input and query address occur
in the short queryWord header. The capacity is printed from the address width
and charged against the actual explicit table on the guessed tape. -/
noncomputable section
namespace Paper7.WilliamsIKW.HistoryFile
open WilliamsHierarchy WilliamsTableau WilliamsCertificate WilliamsLex NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers MainUniform.SparseLogic CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {p : WilliamsHierarchy.Program}

structure Request (p : WilliamsHierarchy.Program) where
  I : WilliamsTableau.Instance
  addr : Fin (WilliamsLex.span p I) → Bool
  table : Fin (capacity p I) → Bool
  extra : Files.Word

namespace Request
def head (I : WilliamsTableau.Instance) : Files.Word := Files.pair (tally I.exponent) (Files.pair I.x [])
def queryWord (q : Request p) : Files.Word := Files.pair (tally q.I.exponent) (Files.pair q.I.x (List.ofFn q.addr))
def rest (q : Request p) : Files.Word := List.ofFn q.table ++ q.extra
def disk_ (q : Request p) : Files.Word := disk q.queryWord q.rest
def old (q : Request p) : Evidence p := ⟨q.I, q.table, [], q.extra⟩
def lookup (q : Request p) : WilliamsLex.Lookup := ⟨WilliamsLex.span p q.I, q.table, q.addr⟩
def value (q : Request p) : Prop := q.old.valid ∧ q.lookup.value = true

theorem fixed_header (q : Request p) : q.queryWord = head q.I ++ List.ofFn q.addr := by
  simp [queryWord, head, Files.pair, Relativized.Counter.Tagged.pairWord, List.append_assoc]
theorem parsed : Computes (disk_ (p:=p)) queryWord ∧ Computes (disk_ (p:=p)) rest :=
  ⟨Batch.parsed.1.reindex (fun q => ⟨queryWord q, rest q⟩), Batch.parsed.2.reindex (fun q => ⟨queryWord q, rest q⟩)⟩
theorem capacity_file : N (disk_ (p:=p)) (fun q => capacity p q.I) := by
  have addr : Computes (disk_ (p:=p)) (fun q => List.ofFn q.addr) := parsed.1.second.second
  have w : N (disk_ (p:=p)) (fun q => WilliamsLex.span p q.I) :=
    (NativeValueOracle.Capped.totalize addr).length_.computes.congr (fun q => congrArg tally (List.length_ofFn ..))
  obtain ⟨D, o, A, e, compute⟩ := WorkTape.exponential (disk_ (p:=p)) _ w
  refine ⟨D, o, A*2^e, e, ?_⟩
  intro q
  have bound : capacity p q.I ≤ q.disk_.length := by
    change capacity p q.I ≤ ((List.ofFn q.table ++ q.extra) ++ false :: (Files.pair q.queryWord []).reverse).length
    simp only [List.length_append, List.length_cons, List.length_ofFn]; omega
  obtain ⟨t, ht, ok⟩ := compute q
  have budget : A*(q.disk_.length+2^(WilliamsLex.span p q.I)+1)^e ≤
      (A*2^e)*(q.disk_.length+1)^e := by
    change 2^(WilliamsLex.span p q.I) ≤ q.disk_.length at bound
    rw [Nat.mul_assoc, ←mul_pow]
    exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) e)
  exact ⟨t, ht.trans budget, space_mono ok budget⟩
theorem evidence_file : Computes (disk_ (p:=p)) (Evidence.file ∘ old) := by
  let s := disk_ (p:=p)
  have a : N s (fun q => q.I.exponent) := parsed.1.first
  have x : Computes s (fun q => q.I.x) := parsed.1.second.first
  have header_ := capacity_file.both (a.both (x.both (constant s []).computes))
  apply (header_.both parsed.2).congr
  intro q
  change Files.pair _ _ = Files.pair (WilliamsLex.header _ _ _ ++ []) _
  rw [List.append_nil]; rfl
theorem lookup_file : Computes (disk_ (p:=p)) (Lookup.file ∘ lookup) :=
  (evidence_file.then_ (Evidence.raw_file.reindex old)).both parsed.1.second.second
theorem judged (p : WilliamsHierarchy.Program) : ∃V : ReductionLanguages.Verifier, ∀q : Request p,
    Accepts V.decider (CircuitLanguages.Fields.word q.disk_) ↔ q.value := by
  have valid_ : Test (disk_ (p:=p)) (fun q => q.old.valid) :=
    evidence_file.then_ ((Evidence.validity_file p).reindex old)
  have lookup_ : Test (disk_ (p:=p)) (fun q => q.lookup.value=true) := by
    apply (lookup_file.then_ (Lookup.read_.reindex lookup)).congr
    intro q
    change [q.lookup.value] = [truth (q.lookup.value=true)]
    exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr yes.symm)
  obtain ⟨V, law⟩ := WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize (and_ valid_ lookup_))
  exact ⟨V, fun q => (law q).trans yes⟩
end Request
end Paper7.WilliamsIKW.HistoryFile
#print axioms Paper7.WilliamsIKW.HistoryFile.Request.judged
