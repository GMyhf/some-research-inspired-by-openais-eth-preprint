import ClauseWholeTick

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeHighTerm (mask)
open SharpETH.Compact.NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical (signed serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

def BoundedClause.at (s : BoundedClause) (j : Nat) : WholeStep :=
  ⟨s.n,s.codes.drop j,s.Pending j⟩

theorem advance_eq (s : BoundedClause) (j : Nat) :
    (s.at j).advance=s.at (j+1) := by
  by_cases h : j<s.codes.length
  · have q := List.drop_eq_getElem_cons (l:=s.codes) h
    simp only [BoundedClause.at,WholeStep.advance,q,pending_step s j h]
  · have h0 : s.codes.length≤j := by omega
    have h1 : s.codes.length≤j+1 := by omega
    simp [BoundedClause.at,WholeStep.advance,BoundedClause.Pending,
      List.drop_of_length_le h0,List.drop_of_length_le h1,
      List.take_of_length_le h0,List.take_of_length_le h1]

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length _ _

theorem signedRows_cons {n : Nat} (c : {c : Nat // c/2<n}) (cs : List {c : Nat // c/2<n}) :
    signedRows (c::cs) = pair (signed c.val) (signedRows cs) := by
  simp [signedRows,serial,SharpETH.Compact.NativeSupportNormalize.pair_cat]

theorem literals_length {n : Nat} (xs : List {c : Nat // c/2<n}) :
    xs.length ≤ (signedRows xs).length := by
  induction xs with
  | nil => simp [signedRows,serial]
  | cons x xs ih =>
    rw [List.length_cons,signedRows_cons,plen]
    omega

theorem signedRows_drop {n : Nat} (xs : List {c : Nat // c/2<n}) (j : Nat) :
    (signedRows (xs.drop j)).length ≤ (signedRows xs).length := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons,signedRows_cons,plen]
      have h := ih j
      omega

structure FixedClause (k : Nat) where
  n : Nat
  codes : List {c : Nat // c/2<n}
  width : codes.length ≤ k

def FixedClause.base {k} (s : FixedClause k) : BoundedClause := ⟨s.n,k,s.codes,s.width⟩
def FixedClause.input {k} (s : FixedClause k) := pair (tally s.n) (signedRows s.codes)
def FixedClause.result {k} (s : FixedClause k) := records s.base.stateTerms

theorem actual_fixed_clause (k : Nat) :
    Computes (FixedClause.input (k:=k)) (FixedClause.result (k:=k)) := by
  let N := fun s : FixedClause k=>s.codes.length+1
  let state := fun s : FixedClause k=>fun j : Nat=>(s.base.at j).file
  let X : Nat := 2^k+1
  have loop_ := @computes_trajectory (FixedClause k) N state (fun _=>Nat.zero_lt_succ _) X 1
  have start : Prints (FixedClause.input (k:=k)) (fun s=>state s 0) := by
    have src := copy (FixedClause.input (k:=k))
    have zeros : Prints (FixedClause.input (k:=k)) (fun s=>mask (∅:Finset (Fin s.n))) := by
      apply (src.first.then_ (substitute (fun s : FixedClause k=>tally s.n) (fun _=>[false]))).congr
      intro s
      simp [tally,←List.map_eq_flatMap,mask,List.ofFn_const]
    have seed : Prints (FixedClause.input (k:=k)) (fun s=>records ([∅]:List (Finset (Fin s.n)))) := by
      apply (zeros.both (constant (FixedClause.input (k:=k)) [])).congr
      intro s
      rw [records_cons]; rfl
    exact src.first.both (src.second.both seed)
  have head (s : FixedClause k) :
      2*s.n+1+(2*(signedRows s.codes).length+1) ≤ (state s 0).length := by
    simp only [state,FixedClause.base,BoundedClause.at,WholeStep.file,plen,List.drop_zero,
      tally,List.length_replicate]
    omega
  have budget : ∀ s : FixedClause k, N s ≤ X*((state s 0).length+1)^1 := by
    intro s
    have l := literals_length s.codes
    have h := head s
    have le : N s ≤ (state s 0).length+1 := by dsimp only [N]; omega
    rw [pow_one]
    exact le.trans (Nat.le_mul_of_pos_left _ (show 0<X from Nat.zero_lt_succ _))
  have span : ∀ s : FixedClause k, ∀ j ≤ N s, (state s j).length ≤ X*((state s 0).length+1)^1 := by
    intro s j _
    have h := signedRows_drop s.codes j
    have p := pending_length s.base j
    change (s.base.Pending j).length ≤ 2^k at p
    have m := Nat.mul_le_mul_right (2*s.n+1) p
    have init := head s
    have eq : (state s j).length = 2*s.n+1 +
        (2*(signedRows (s.codes.drop j)).length+1+
          (s.base.Pending j).length*(2*s.n+1)) := by
      simp only [state,FixedClause.base,BoundedClause.at,WholeStep.file,plen,
        records_length,tally,List.length_replicate]
    have run : (state s j).length ≤ (state s 0).length + 2^k*(2*s.n+1) := by
      rw [eq]
      omega
    have b : 2*s.n+1 ≤ (state s 0).length+1 := by omega
    have mul_bound := Nat.mul_le_mul_left (2^k) b
    rw [pow_one,show X=2^k+1 from rfl,Nat.add_mul,Nat.one_mul]
    omega
  have step :
      Computes (fun p : Σ s : FixedClause k, Fin (N s)=>false::state p.1 p.2.val)
        (fun p=>decide (p.2.val+1=N p.1)::state p.1 (p.2.val+1)) := by
    apply (whole_tick.reindex (fun p : Σ s : FixedClause k, Fin (N s)=>p.1.base.at p.2.val)).congr
    intro p
    change (p.1.base.at p.2.val).remaining.isEmpty ::
      (p.1.base.at p.2.val).advance.file = _
    rw [advance_eq]
    have b := p.2.isLt
    suffices h : (p.1.codes.drop p.2.val).isEmpty=decide (p.2.val+1=N p.1) by
      exact congrArg₂ List.cons h rfl
    have b' : p.2.val≤p.1.codes.length := by dsimp [N] at b; omega
    cases e : p.1.codes.drop p.2.val with
    | nil =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [N,show p.2.val=p.1.codes.length by omega]
    | cons x xs =>
      have z := congrArg List.length e
      simp [List.length_drop] at z
      simp [N,show p.2.val≠p.1.codes.length by omega]
  have run := loop_ budget span step
  have last : Prints (fun s=>state s (N s)) (FixedClause.result (k:=k)) := by
    have raw := copy (fun s : FixedClause k=>state s (N s))
    apply raw.second.second.congr
    intro s
    change records (s.base.Pending (N s)) = records s.base.stateTerms
    unfold BoundedClause.Pending BoundedClause.stateTerms
    rw [List.take_of_length_le (by dsimp [N,FixedClause.base]; omega)]
  exact start.computes.then_ (run.then_ last.computes)

def FixedClause.canonicalRow {k} (s : FixedClause k) :=
  pair (tally s.n) (SharpUpper.Canonical.row (s.codes.map Subtype.val))

theorem actual_canonical_clause (k : Nat) :
    Computes (FixedClause.canonicalRow (k:=k)) (FixedClause.result (k:=k)) := by
  have base := copy (FixedClause.canonicalRow (k:=k))
  have body : Prints (FixedClause.canonicalRow (k:=k))
      (fun s => signedRows s.codes) := by
    have p : Prints (FixedClause.canonicalRow (k:=k))
        (fun s => pair (tally (s.codes.map Subtype.val).length)
          (serial ((s.codes.map Subtype.val).map signed))) := base.second
    apply p.second.congr
    intro s
    simp [signedRows]
  have setup : Prints (FixedClause.canonicalRow (k:=k)) (FixedClause.input (k:=k)) :=
    base.first.both body
  exact setup.computes.then_ (actual_fixed_clause k)

#print axioms actual_canonical_clause
#print axioms advance_eq
#print axioms actual_fixed_clause
end SharpETH.GeneralSender.ClauseBank
