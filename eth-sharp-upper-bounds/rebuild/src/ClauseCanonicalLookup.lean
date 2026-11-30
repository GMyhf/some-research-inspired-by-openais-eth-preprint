import ClauseWholeRun
import ClauseBinaryAddress

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical (row rowRecords)

structure ActualCanonicalAt (k : Nat) where
  n : Nat
  clauses : List (List {c : Nat // c/2<n})
  bound : ∀ C ∈ clauses, C.length ≤ k
  big : List Bool
  fits : highIndex big < clauses.length

def ActualCanonicalAt.table {k} (s : ActualCanonicalAt k) :=
  rowRecords (s.clauses.map (List.map Subtype.val))

def ActualCanonicalAt.input {k} (s : ActualCanonicalAt k) :=
  pair (tally s.n) (pair s.big s.table)

def ActualCanonicalAt.address {k} (s : ActualCanonicalAt k) : AddressBits :=
  ⟨s.clauses.map (row ∘ List.map Subtype.val),s.big,by simpa using s.fits⟩

def ActualCanonicalAt.clause {k} (s : ActualCanonicalAt k) : FixedClause k :=
  ⟨s.n,s.clauses[highIndex s.big]'s.fits,s.bound _ (List.getElem_mem s.fits)⟩

theorem raw_canonical_lookup_matches {k} (s : ActualCanonicalAt k) :
    s.address.lookup.out = row (s.clause.codes.map Subtype.val) := by
  simp [ActualCanonicalAt.address,AddressBits.lookup,ClauseAt.out,ActualCanonicalAt.clause]

theorem canonical_single_clause (k : Nat) :
    Computes (ActualCanonicalAt.input (k:=k))
      (fun s=>s.clause.result) := by
  let Src := ActualCanonicalAt.input (k:=k)
  let Ad := ActualCanonicalAt.address (k:=k)
  let Job := ActualCanonicalAt.clause (k:=k)
  let q : ActualCanonicalAt k → List Bool := AddressBits.src ∘ Ad
  have raw := copy Src
  have addr : Prints Src q := by
    apply raw.second.congr
    intro s
    simp [q,AddressBits.src,Ad,ActualCanonicalAt.address,ActualCanonicalAt.table,rowRecords,rowBank]
  have run : Computes q (fun s=>s.address.lookup.out) :=
    @Computes.reindex AddressBits (ActualCanonicalAt k) AddressBits.src
      (fun s=>s.lookup.out) actual_binary_clause_lookup Ad
  have h := @Computes.then_ (ActualCanonicalAt k) Src q (fun s=>s.address.lookup.out)
      addr.computes run
  have inner : Computes Src (fun s=>s.clause.canonicalRow) := by
    apply (raw.first.computes.both h).congr
    intro s
    rw [raw_canonical_lookup_matches]
    rfl
  exact @Computes.then_ (ActualCanonicalAt k) Src (fun s=>s.clause.canonicalRow)
      (fun s=>s.clause.result) inner
      (@Computes.reindex (FixedClause k) (ActualCanonicalAt k) _ _
        (actual_canonical_clause k) Job)

#print axioms raw_canonical_lookup_matches
#print axioms canonical_single_clause
end SharpETH.GeneralSender.ClauseBank
