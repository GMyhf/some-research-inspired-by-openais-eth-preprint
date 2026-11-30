import Paper7.DNNFOriginalPublicBagRegisters

/-! First pass over the tagged unary headers and grammar computes full
source length, including literal signs, list tags and tree punctuation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def line (i : Fin 9) : Geometry.Token→Stmt RecordSource.Sym 9
  | .single _=>.inc i | .pair _=>advance i 2 | .word b=>.seq (copyAdd 2 i 8) (advance i (if b then 2 else 1))
def measure : Item→Stmt RecordSource.Sym 43
  | .digit=>outer (.inc 2) | .slot=>outer (.inc 3) | .token z=>outer (line 1 z)
def fee (a : ℕ) : Geometry.Token→ℕ | .single _=>1 | .pair _=>3 | .word b=>7*a+2+((if b then 2 else 1)+1)
def cost (a w : ℕ) (ts : List Geometry.Token):=2*a+2*w+((ts.map (fun z=>fee a z+1)).sum)

theorem measured (base a w : ℕ) (z : Geometry.Token) :
    Does (measure (.token z)) (bank 0 base a w 0 0 0 []) (fee a z) (bank 0 (base+part a z) a w 0 0 0 []) := by
  let S:=small 0 base a w 0 0 0 []
  apply parent_run 33 (s:=S) (t:=small 0 (base+part a z) a w 0 0 0 [])
  cases z with
  | single b=>
    change Does (.inc 1) S 1 (small 0 (base+1) a w 0 0 0 [])
    rw [←set_base 0 base a w 0 0 0 (base+1) []]
    exact Does.inc .. 
  | pair b=>
    change Does (advance 1 2) S 3 (small 0 (base+2) a w 0 0 0 [])
    rw [←set_base 0 base a w 0 0 0 (base+2) []]
    exact advanced S 1 2
  | word b=>
    let d:=if b then 2 else 1
    have read_ : Does (copyAdd 2 1 8) S (7*a+2) (S.set 1 (base+a)):=copied S 2 1 8 (by decide) (by decide) (by decide) rfl
    have inc_:=advanced (small 0 (base+a) a w 0 0 0 []) 1 d
    change Does _ _ _ ((small 0 (base+a) a w 0 0 0 []).set 1 (base+a+d)) at inc_
    change Does _ _ _ ((small 0 base a w 0 0 0 []).set 1 (base+a)) at read_
    rw [set_base] at read_ inc_
    have added : base+a+d=base+part a (.word b):=by cases b <;> simp [d,part,Nat.add_assoc]
    rw [added] at inc_
    exact Does.seq read_ inc_

theorem digits (a n : ℕ) : Fold.Pass measure (bank 0 0 a 0 0 0 0 []) (List.replicate n .digit) (2*n) (bank 0 0 (a+n) 0 0 0 0 []):=by
  induction n generalizing a with
  | zero=>simpa using Fold.Pass.nil (code:=measure) (bank 0 0 a 0 0 0 0 [])
  | succ n ih=>
    let S:=small 0 0 a 0 0 0 0 []
    have add : Does (.inc 2) S 1 (S.set 2 (a+1)):=Does.inc ..
    change Does _ _ _ ((small 0 0 a 0 0 0 0 []).set 2 (a+1)) at add
    rw [set_a] at add
    have h:=Fold.Pass.cons (code:=measure) (x:=Item.digit) (parent_run 33 add) (ih (a+1))
    simpa only [List.replicate_succ,Nat.mul_succ,show a+1+n=a+(n+1) from by omega,Nat.add_comm (1+1)] using h

theorem slots (a w n : ℕ) : Fold.Pass measure (bank 0 0 a w 0 0 0 []) (List.replicate n .slot) (2*n) (bank 0 0 a (w+n) 0 0 0 []):=by
  induction n generalizing w with
  | zero=>simpa using Fold.Pass.nil (code:=measure) (bank 0 0 a w 0 0 0 [])
  | succ n ih=>
    let S:=small 0 0 a w 0 0 0 []
    have add : Does (.inc 3) S 1 (S.set 3 (w+1)):=Does.inc ..
    change Does _ _ _ ((small 0 0 a w 0 0 0 []).set 3 (w+1)) at add
    rw [set_w] at add
    have h:=Fold.Pass.cons (code:=measure) (x:=Item.slot) (parent_run 33 add) (ih (w+1))
    simpa only [List.replicate_succ,Nat.mul_succ,show w+1+n=w+(n+1) from by omega,Nat.add_comm (1+1)] using h

theorem tokens (a w base : ℕ) (ts : List Geometry.Token) :
    Fold.Pass measure (bank 0 base a w 0 0 0 []) (ts.map .token) ((ts.map (fun z=>fee a z+1)).sum)
      (bank 0 (base+(ts.map (part a)).sum) a w 0 0 0 []) := by
  induction ts generalizing base with
  | nil=>simpa using Fold.Pass.nil (code:=measure) (bank 0 base a w 0 0 0 [])
  | cons z zs ih=>
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using Fold.Pass.cons (measured base a w z) (ih (base+part a z))

theorem first_pass (a w : ℕ) (ts : List Geometry.Token) :
    Fold.Pass measure (Fold.Replay.zero RecordSource.Sym 43) (file a w ts) (cost a w ts)
      (bank 0 ((ts.map (part a)).sum) a w 0 0 0 []):=by
  rw [zero]
  have d:=digits 0 a
  have s:=slots a 0 w
  have t:=tokens a w 0 ts
  simp only [Nat.zero_add] at d s t
  exact (d.join s).join t

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.first_pass
