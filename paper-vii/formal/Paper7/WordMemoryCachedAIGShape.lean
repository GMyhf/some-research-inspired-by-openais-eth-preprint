import Paper7.WordMemoryCachedAIGColumns

/-! Exact declarations, count and output index of each original
width-indexed comparator. No cached or unused node is discarded. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat

def segment {α : Type} (w j : ℕ):List (AIG.Decl α):=
  let a:=w-j;let b:=2*w-j;let s:=begin_ w j
  [pairA a b,pairB a b,pairX s]++if j=0 then [finish s 0] else [link s,finish s 1]
def listing (w : ℕ):List (AIG.Decl (Fin (w+w))):=
  (atomGraph (w+w)).nodes.toList++(List.range w).flatMap (segment w)

theorem append_column (w j : ℕ) (fit:j<w):
    (columns w (j+1)).nodes.toList=(columns w j).nodes.toList++segment w j:=by
  have size:=(invariant w j (Nat.le_of_lt fit)).size
  by_cases z:j=0
  · subst j
    change (firstGraph (columns w 0) (w-0) (2*w-0)).nodes.toList=_
    simp [firstGraph,xorGraph,Graph.push,Array.toList_push,size,segment,List.append_assoc]
  · rw [columns,if_neg z]
    simp [nextGraph,xorGraph,Graph.push,Array.toList_push,size,segment,z,List.append_assoc]

theorem prefix_list (w j : ℕ) (fit:j≤w):
    (columns w j).nodes.toList=(atomGraph (w+w)).nodes.toList++(List.range j).flatMap (segment w):=by
  induction j with
  | zero=>simp [columns]
  | succ j ih=>rw [append_column w j (by omega),ih (by omega),List.range_succ];simp [List.append_assoc]

theorem one_column (w j : ℕ) (inside:j<w):
    (columns w j).carry (leftPin w j) (negate (rightPin w j)) (cin w j)=(columns w (j+1),cin w (j+1)):=by
  let G:=columns w j;let a:=w-j;let b:=2*w-j
  have S:Current w j G:=invariant w j (Nat.le_of_lt inside)
  have h0:0<a:=by dsimp [a];omega
  have lt:a<b:=by dsimp [a,b];omega
  have bound:b<G.nodes.size:=by rw [S.size];simp only [begin_];dsimp [b];split <;>omega
  obtain ⟨m1,m2⟩:=S.unused j le_rfl inside
  by_cases z:j=0
  · have first_:G.carry (b,false) (a,true) (0,true)=(firstGraph G a b,(G.nodes.size+3,true)):=
      (first_column G S.proper a b h0 lt bound m1 m2).1
    change G.carry (b,false) (a,true) (cin w j)=_
    rw [show cin w j=(0,true) by simp [cin,z],first_,columns,if_pos z,S.size]
    apply congrArg (fun i : ℕ=>(firstGraph G a b,i,true))
    simp [begin_,z]
  · have later:G.carry (b,false) (a,true) (G.nodes.size-1,true)=(nextGraph G a b,(G.nodes.size+4,true)):=
      (later_column G S.proper a b h0 lt bound m1 m2).1
    change G.carry (b,false) (a,true) (cin w j)=_
    rw [show cin w j=(G.nodes.size-1,true) by simp [cin,z,S.size],later,columns,if_neg z,S.size]
    apply congrArg (fun i : ℕ=>(nextGraph G a b,i,true))
    simp [begin_,z];omega

theorem consecutive (w j n : ℕ) (fit:j+n≤w):
  walk (leftPin w) (negate ∘ rightPin w) j n (columns w j,cin w j)=(columns w (j+n),cin w (j+n)):=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    rw [walk,Function.comp_apply,one_column _ _ (by omega),ih _ (by omega)]
    rw [show j+1+n=j+(n+1) by omega]

theorem exact_shape (w : ℕ):
    (original w).aig.decls.toList=listing w ∧
    (original w).aig.decls.size=(if w=0 then 1 else 7*w) ∧
    pin (original w).ref=(7*w-1,false):=by
  have path:=consecutive w 0 w (by omega)
  change walk (leftPin w) (negate ∘ rightPin w) 0 w (atomGraph (w+w),(0,true))=_ at path
  rw [Nat.zero_add] at path
  have actual:=reconstructed w
  rw [rebuilt,path] at actual
  have G:=congrArg Prod.fst actual
  have R:=congrArg Prod.snd actual
  change graph (original w).aig=columns w w at G
  change pin (original w).ref=negate (cin w w) at R
  have nodes:=congrArg Graph.nodes G
  refine ⟨(congrArg Array.toList nodes).trans (prefix_list w w le_rfl),?_,?_⟩
  · change (original w).aig.decls=(columns w w).nodes at nodes
    rw [nodes,(invariant w w le_rfl).size];by_cases z:w=0 <;>simp [begin_,z];omega
  · rw [R];by_cases z:w=0 <;>simp [negate,cin,begin_,z];omega

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.exact_shape
