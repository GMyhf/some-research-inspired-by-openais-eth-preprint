import Paper7.QuadraticVerifierPhysicalOutputFile
import Paper7.QuadraticVerifierPhysicalStreamInput

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open CircuitLanguages

/-- Each physical record names one of the three receiving tapes. -/
inductive Event where | dimension | rank | data (x : Bool) deriving DecidableEq

def first : Event→Bool | .data _=>true | _=>false
def second : Event→Bool | .rank=>true | .data b=>b | .dimension=>false
def event (a b : Bool):Event:=if a then .data b else if b then .rank else .dimension
theorem decode (x : Event):event (first x) (second x)=x:=by cases x <;>rfl

def bits (x : Event):List Bool:=[first x,second x]
def binary (xs : List Event):List Bool:=xs.flatMap bits
def inputs (xs : List Event):ℕ:=xs.count .dimension
def rank (xs : List Event):ℕ:=xs.count .rank
def payload (xs : List Event):List Bool:=xs.filterMap (fun x=>match x with | .data b=>some b | _=>none)

theorem size (xs : List Event):(binary xs).length=2*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [binary,List.flatMap_cons,List.length_append,bits,List.length_cons,List.length_nil,List.length_cons] at ih ⊢;omega

def invalid:List Event:=[.rank,.data false,.data true]
def exchange : Tape.FinalRows→List Event
  | none=>invalid
  | some (d,rs)=>.data false::(List.replicate d .dimension++rs.flatMap (fun r=>.rank::r.map .data))

theorem data_only (r : List Bool):inputs (r.map .data)=0 ∧ rank (r.map .data)=0 ∧ payload (r.map .data)=r:=by
  induction r with
  | nil=>decide
  | cons b r h=>obtain ⟨x,y,z⟩:=h;simp [inputs,rank,payload] at x y z ⊢;exact ⟨x,y,z⟩

theorem gathered (rs : List (List Bool)):let e:=rs.flatMap (fun r=>Event.rank::r.map .data)
    inputs e=0 ∧ rank e=rs.length ∧ payload e=rs.flatten:=by
  induction rs with
  | nil=>decide
  | cons a as h=>
    obtain ⟨p,q,s⟩:=data_only a
    obtain ⟨x,y,z⟩:=h
    simp only [inputs,rank,payload] at p q s x y z ⊢
    simp [List.count_append,List.filterMap_append,p,q,s,x,y,z]

theorem observed (d : ℕ) (rs : List (List Bool)):let e:=exchange (some (d,rs))
    inputs e=d ∧ rank e=rs.length ∧ payload e=false::rs.flatten:=by
  obtain ⟨a,b,c⟩:=gathered rs
  simp only [inputs,rank,payload] at a b c
  simp [exchange,inputs,rank,payload,List.count_append,List.filterMap_append,a,b,c]
  apply List.count_eq_zero.mpr;simp

def bucket (m : ℤ→Bool) (n s p d : ℕ):ℕ→List Event
  | 0=>if Layout.rejected m n s p then invalid else .data false::List.replicate d .dimension
  | r+1=>if Layout.rejected m n s p then [] else if Layout.wanted m n s p r then
       .rank::(Layout.rowWord m n s p d r).map .data else []

theorem groups (m : ℤ→Bool) (n s p d : ℕ):(List.range (s+1)).flatMap (bucket m n s p d)=
    exchange (if Layout.rejected m n s p then none else some (d,Layout.readRows m n s p d)):=by
  rw [List.range_succ_eq_map]
  cases reject:Layout.rejected m n s p with
  | true=>simp [bucket,exchange,reject,List.flatMap_map]
  | false=>
    let test:=fun i : Fin s=>Layout.wanted m n s p i.val
    let row:=fun i : Fin s=>Layout.rowWord m n s p d i.val
    have take (xs : List (Fin s)):xs.flatMap (fun i=>if test i then Event.rank::(row i).map .data else [])=
        ((xs.filter test).map row).flatMap (fun bs=>Event.rank::bs.map .data):=by
      induction xs with
      | nil=>rfl
      | cons i is ih=>cases pick:test i <;>simp [pick,ih]
    simp only [List.flatMap_cons,List.flatMap_map,bucket,reject,Bool.false_eq_true,if_false,exchange,List.cons_append]
    rw [←List.map_coe_finRange s,List.flatMap_map]
    exact congrArg (fun t=>Event.data false::(List.replicate d Event.dimension++t)) (take (List.finRange s))

theorem bucket_bound (m : ℤ→Bool) (n s p d i : ℕ) (small:d≤n):(bucket m n s p d i).length≤polyCells n+3:=by
  have nd:n≤polyCells n:=by unfold polyCells;omega
  have cap:=Layout.monotone small
  cases i <;>simp only [bucket] <;>split_ifs <;>simp [invalid,Layout.rowWord] <;>omega

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.groups

