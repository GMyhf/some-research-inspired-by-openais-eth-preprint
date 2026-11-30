import Paper7.NormalBarrierSparseWalshCIBitProgram

/-! Single-pass output. A leaf is loaded once, its true count is
decoded by the same signed division block, and each retained original
address is materialized before it is appended to the list. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier TraceSlices Condenser Parameters Work Trie QuotientRecovery.BinaryBasis CircuitEncoding

def scan (w : ℕ) (m : Trie.Tree (prepare w).width) : List (X (prepare w).width)→Job (List (X w×ℤ))
  | []=>([],1)
  | i::is=>
    let tail_:=scan w m is
    let z:=countedRead _ m i
    if z.1=0 then (tail_.1,tail_.2+z.2+1) else
      let x:=entry (packed ((prepare w).project i))
      let y:=Register.quotient z.1 (2^((prepare w).width-w))
      ((x,y)::tail_.1,tail_.2+z.2+w+4)

theorem scan_value (w : ℕ) (m : Trie.Tree (prepare w).width) (xs : List (X (prepare w).width)) :
    (scan w m xs).1=(xs.filter (fun i=>decide (read _ m i≠0))).map
      (fun j=>((prepare w).project j,Register.quotient (read _ m j) (2^((prepare w).width-w)))) := by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    have e:entry (packed ((prepare w).project i))=(prepare w).project i:=funext (entry_packed _)
    by_cases z:read _ m i=0 <;> simp [scan,read_price,z,ih,e]

theorem scan_cost (w : ℕ) (m : Trie.Tree (prepare w).width) (xs : List (X (prepare w).width)) :
    (scan w m xs).2≤1+xs.length*((prepare w).width+w+5) := by
  induction xs with
  | nil=>simp [scan]
  | cons i xs ih=>
    by_cases z:read _ m i=0 <;> simp only [scan,read_price,z,if_true,if_false,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega

structure Answer (w : ℕ) where
  spectrum : List (X w×ℤ)
  accepted : ℤ

def report (t s : ℕ) (c : Circuit (Fin w)) : Job (Answer w) :=
  let y:=original t s c
  let xs:=scan w y.1 (keys y.1)
  let z:=countedRead _ y.1 0
  let count_:=Register.quotient z.1 (2^((prepare w).width-w))
  (⟨xs.1,count_⟩,y.2+keyWork y.1+xs.2+z.2+3)

theorem report_value (t s : ℕ) (c : Circuit (Fin w)) :
    (report t s c).1=⟨emit w (original t s c).1,count w (original t s c).1⟩ := by
  simp only [report,scan_value,read_price,emit,active,count]

theorem result_size (t s : ℕ) (c : Circuit (Fin w)) :
    let m:=(original t s c).1
    (keys m).length≤s ∧ nodes m≤1+2*(prepare w).width*s := by
  let v:=(prepare w).width
  let k:=min s (2^v)
  rw [original_eq,circuitExecution,Work.execute]
  dsimp only
  exact ⟨(state_size ..).1.trans (min_le_left ..),(state_size ..).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left ..)) 1)⟩

theorem report_cost (t s : ℕ) (c : Circuit (Fin w)) :
    let v:=(prepare w).width
    (report t s c).2≤(original t s c).2+(6*(w+v+5))*(s+1) := by
  let v:=(prepare w).width
  let m:=(original t s c).1
  obtain ⟨len,nodes_⟩:=result_size t s c
  have l:(keys m).length≤s:=len
  have cap:nodes m≤1+2*v*s:=nodes_
  have tr:=key_cost m
  have seen:=scan_cost w m (keys m)
  have a:=Nat.mul_le_mul_left (2*v) l
  have b:=Nat.mul_le_mul_right (v+w+5) l
  change (scan w m (keys m)).2≤1+(keys m).length*(v+w+5) at seen
  simp only [report,read_price]
  change (original t s c).2+keyWork m+(scan w m (keys m)).2+(v+1)+3≤(original t s c).2+6*(w+v+5)*(s+1)
  nlinarith only [cap,tr,seen,a,b,Nat.zero_le (v*s),Nat.zero_le (w*s),Nat.zero_le s,Nat.zero_le w,Nat.zero_le v]

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.report_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.report_cost
