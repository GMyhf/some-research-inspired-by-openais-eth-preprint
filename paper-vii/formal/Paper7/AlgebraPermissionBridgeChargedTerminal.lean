import Paper7.AlgebraPermissionBridgeChargedCost

/-! One physical-input terminal with a polynomial envelope for the gates
of every adaptive component decision, every arithmetic word, and all
candidate invocations, including failed candidates. -/
namespace Paper7.PermissionBridgeChargedTerminal
open Finset BooleanExpressions BinaryPanel PermissionBridgeReach PermissionBridgeFind PermissionBridgeBrute
  PermissionBridgeGateNode PermissionBridgeGateSearch PermissionBridgeGateReach PermissionBridgeGateLeaf
  PermissionBridgeGateTables PermissionBridgeGateTiny PermissionBridgeArithmetic PermissionBridgeWords
  PermissionBridgeChargedRun CopyCuts

variable {n K:ℕ} (G:Graph (Fin n)) (a:Fin n)
def erased (p:Pair n):Graph (Fin n):=result (table (arc (some p))) (fun z=>G z.1 z.2)

theorem erased_eq (p:Pair n):erased G p=delete G p.1 p.2:=by
  funext x y;exact (PermissionBridgeGateTables.read ..).trans (directed (some p) G x y)

theorem erased_cost (p:Pair n):(table (arc (some p))).length≤n^2:=by
  apply (size (arc (some p)) 1 (fun _ _=>by unfold arc;split <;> exact le_rfl)).trans_eq
  simp

def hasBridge (p:Pair n):Bool:=(search (erased G p)).isSome

theorem hasBridge_eq (p:Pair n):hasBridge G p=(find (delete G p.1 p.2)).isSome:=by
  unfold hasBridge;rw [searched,erased_eq]

def candidate (p:Pair n):Work (Option ℕ):=
  let D:=erased G p
  let Q:=connected (some p) none a
  let pre:=(table (arc (some p))).length+Q.length+(pairs (Fin n)).length*((flags (n:=n) none).length+1)+n^2+3
  credit pre <| if G p.1 p.2 then
    if Q.eval (fun z=>G z.1 z.2) then
      if hasBridge G p then execute n n D p.2 p.1 else ⟨none,0⟩
    else ⟨some 0,0⟩
  else ⟨none,0⟩

theorem candidate_eq (p:Pair n):(candidate G a p).answer=PermissionBridgeTerminal.candidate G a p:=by
  simp only [candidate,credit,erased_eq,PermissionBridgeTerminal.candidate,connected_bit,hasBridge_eq,Fintype.card_fin]
  change Work.answer (α:=Option ℕ) (if G p.1 p.2=true then if component (shadow (delete G p.1 p.2)) a=univ then _ else _ else _)=_
  split
  next live=>split
             next on=>cases e:find (delete G p.1 p.2) with
                      | none=>rfl
                      | some y=>exact correct n n _ _ _ (by simp)
             next=>rfl
  next=>rfl

def candidateBudget (n:ℕ):ℕ:=n^2+(atMost n+3*n+1)+searchBudget n+n^2+3+2*n*perNode n (n*(n+2)+1)

theorem candidate_cost (p:Pair n):(candidate G a p).gates≤candidateBudget n:=by
  have q:=connected_size (some p) none a
  have b:=erased_cost p
  have f: (pairs (Fin n)).length*((flags (n:=n) none).length+1)≤searchBudget n:=by
    rw [length_pairs,Fintype.card_fin];exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (flags_size (n:=n) none) 1)
  have bound:=PermissionBridgeChargedCost.total (erased G p) n n p.2 p.1 (by simp)
  simp only [candidate,candidateBudget,credit]
  split
  next=>split
        next=>split <;> (try dsimp only) <;> omega
        next=>dsimp only;omega
  next=>dsimp only;omega

def scan (F:α→Work (Option ℕ)):List α→Work (Option ℕ)
  | []=>⟨none,0⟩
  | x::xs=>let p:=F x;match p.answer with
    | some k=>⟨some k,p.gates+1⟩
    | none=>credit (p.gates+1) (scan F xs)

theorem scan_eq (F:α→Work (Option ℕ))(xs:List α):
    (scan F xs).answer=xs.findSome? (fun x=>(F x).answer):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases eq:(F x).answer <;> simp [scan,List.findSome?,eq,credit,ih]

theorem scan_cost (F:α→Work (Option ℕ))(xs:List α)(B:ℕ)(cap:∀x,(F x).gates≤B):
    (scan F xs).gates≤xs.length*(B+1):=by
  induction xs with
  | nil=>simp [scan]
  | cons x xs ih=>have h:=cap x;cases eq:(F x).answer <;> simp only [scan,eq,credit,List.length_cons,Nat.succ_mul] <;> omega

def evaluate:Work (Option ℕ):=
  if n≤6 then let p:=word (tiny (width n) a none) (fun z=>G z.1 z.2);⟨some p.answer,p.gates⟩
  else let q:=connected none none a;credit (q.length+1) <|
    if q.eval (fun z=>G z.1 z.2) then scan (candidate G a) (pairs (Fin n)) else ⟨some 0,0⟩

theorem evaluate_eq:(evaluate G a).answer=PermissionBridgeTerminal.evaluate G a:=by
  simp only [evaluate,PermissionBridgeTerminal.evaluate,Fintype.card_fin,word,credit,connected_bit]
  split
  next tiny_=>simp only [cycle_word]
              exact congrArg some (PermissionBridgeArithmetic.read _ (by
                rw [cycle_count];exact PermissionBridgeWords.cycles G a n (by simp)))
  next large=>change Work.answer (α:=Option ℕ) (if component (shadow G) a=univ then _ else _)=_
              split
              next=>simp only [scan_eq,candidate_eq]
              next=>rfl

def budget(n K:ℕ):ℕ:=n^2*(3*K+1)+(atMost n+3*n+1)+1+n^2*(candidateBudget n+1)+
    (n*(n+2)+1+720*(3*n+1+(n*(n+2)+1)+gateBudget (n*(n+2)+1))+(n*(n+2)+1))

def physical (a:Fin n)(x:CopyCuts.Port n K→Bool):Work (Option ℕ):=
  let A:=table (permission (n:=n) (K:=K));credit A.length (evaluate (result A x) a)

theorem physical_eq (x:CopyCuts.Port n K→Bool):(physical a x).answer=PermissionBridgeTerminal.evaluate (PermissionBridgeTerminal.originalGraph x) a:=by
  change (evaluate _ a).answer=_
  rw [evaluate_eq];congr 1;funext u v;exact PermissionBridgeGateTables.physical x u v

theorem sound (x:CopyCuts.Port n K→Bool)(size:2≤n)(k:ℕ)(accepted:(physical a x).answer=some k):k=countCNF a x:=
  PermissionBridgeTerminal.original size a x k ((physical_eq a x) ▸ accepted)

theorem price (x:CopyCuts.Port n K→Bool):(physical a x).gates≤budget n K:=by
  let A:=table (permission (n:=n) (K:=K))
  let G:=result A x
  have b:A.length≤n^2*(3*K+1):=physical_size
  have q:=connected_size (none:Option (Pair n)) none a
  have scan_:=scan_cost (candidate G a) (pairs (Fin n)) (candidateBudget n) (candidate_cost G a)
  rw [length_pairs,Fintype.card_fin] at scan_
  have w:=PermissionBridgeChargedCost.width_polynomial n
  change A.length+(evaluate G a).gates≤_
  simp only [evaluate,credit,word,budget]
  split
  next tiny_=>
    have t:=tiny_size (w:=width n) a none tiny_
    have inc: width n+720*(3*n+1+width n+gateBudget (width n))+width n≤
        (n*(n+2)+1)+720*(3*n+1+(n*(n+2)+1)+gateBudget (n*(n+2)+1))+(n*(n+2)+1):=by unfold gateBudget;gcongr
    dsimp only;omega
  next=>split <;> (try dsimp only) <;> omega

#print axioms evaluate_eq
#print axioms sound
#print axioms price
end Paper7.PermissionBridgeChargedTerminal
