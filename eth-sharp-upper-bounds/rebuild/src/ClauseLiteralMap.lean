import CanonicalLiteralTerm

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpETH.Compact.NativeHighTerm (mask)
open SharpETH.Compact.NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical (signed pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure MapState where
  n : Nat
  code : Nat
  valid : code/2<n
  remaining : List (Finset (Fin n))
  acc : List Bool

def MapState.meta (s : MapState) := pair (tally s.n) (signed s.code)
def MapState.frame (s : MapState) := pair s.meta (pair (records s.remaining) s.acc)
def MapState.src (s : MapState) := false::s.frame
def MapState.item (s : MapState) : CodedTerm :=
  ⟨s.n,s.code,s.valid,s.remaining.headD ∅⟩
def MapState.next (s : MapState) : MapState :=
  if s.remaining.isEmpty then s else
    {s with remaining:=s.remaining.tail,acc:=s.acc++s.item.inner.out}

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length _ _

theorem records_length {n : Nat} (xs : List (Finset (Fin n))) :
    (records xs).length=xs.length*(2*n+1) := by
  induction xs with
  | nil => simp [records,SharpUpper.Canonical.serial]
  | cons x xs ih =>
    rw [records_cons,plen,ih,List.length_cons,Nat.succ_mul xs.length (2*n+1)]
    simp [mask]
    omega

private theorem map_raw : Prints MapState.src MapState.frame := dropOne (fun _=>false) MapState.frame
private theorem map_terms : Prints MapState.src (fun s=>records s.remaining) := map_raw.second.first
private theorem map_meta : Prints MapState.src MapState.meta := map_raw.first
private theorem map_acc : Prints MapState.src MapState.acc := map_raw.second.second

private theorem expect_parts :
    Prints MapState.src (fun s=>pair (mask s.item.prior) (records s.remaining.tail)) := by
  have zero : Prints MapState.src (fun s=>mask (∅:Finset (Fin s.n))) := by
    have p : Prints MapState.src (fun s=>tally s.n) := map_meta.first
    apply (p.then_ (substitute (fun s : MapState=>tally s.n) (fun _=>[false]))).congr
    intro s
    simp [tally,←List.map_eq_flatMap,mask,List.ofFn_const]
  apply (map_terms.ifEmpty (zero.both (constant MapState.src [])) map_terms).congr
  intro s
  cases e:s.remaining with
  | nil => simp [e,MapState.item,records,SharpUpper.Canonical.serial]
  | cons x xs =>
    have h : (records (x::xs)).length≠0 := by rw [records_length]; simp
    rw [if_neg h]
    simp [e,MapState.item,records_cons]

private theorem invoke : Computes MapState.src (fun s=>s.item.inner.out) := by
  let f : MapState→CodedTerm := MapState.item
  let mid : MapState→List Bool := CodedTerm.src ∘ f
  have a : Prints MapState.src mid := by
    have x : Prints MapState.src (fun s=>mask s.item.prior) := expect_parts.first
    exact map_meta.first.both (map_meta.second.both x)
  have b : Computes mid (fun s=>s.item.inner.out) :=
    @Computes.reindex CodedTerm MapState CodedTerm.src (fun s=>s.inner.out) canonical_literal_term f
  exact @Computes.then_ MapState MapState.src mid (fun s=>s.item.inner.out) a.computes b

theorem actual_map_step :
    Computes MapState.src (fun s=>s.remaining.isEmpty::s.next.frame) := by
  have stop : Prints MapState.src (fun s=>[s.remaining.isEmpty]) := by
    apply (map_terms.ifEmpty (constant MapState.src [true]) (constant MapState.src [false])).congr
    intro s
    cases s.remaining <;> simp [records_length]
  have tail_ : Prints MapState.src (fun s=>records s.remaining.tail) := expect_parts.second
  have upd : Computes MapState.src
      (fun s=>pair s.meta (pair (records s.remaining.tail) (s.acc++s.item.inner.out))) :=
    map_meta.computes.both (tail_.computes.both (map_acc.computes.append invoke))
  have next : Computes MapState.src (fun s=>s.next.frame) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty map_terms.computes map_raw.computes upd).congr
    intro s
    cases e:s.remaining with
    | nil =>
      have h : s.remaining.isEmpty=true := by simp [e]
      rw [MapState.next,if_pos h]
      simp [records_length]
    | cons x xs =>
      have h : ¬s.remaining.isEmpty=true := by simp [e]
      rw [MapState.next,if_neg h]
      simp [e,MapState.frame,MapState.meta,records_length]
  exact stop.computes.append next

#print axioms records_length
#print axioms actual_map_step
end SharpETH.GeneralSender.ClauseBank
