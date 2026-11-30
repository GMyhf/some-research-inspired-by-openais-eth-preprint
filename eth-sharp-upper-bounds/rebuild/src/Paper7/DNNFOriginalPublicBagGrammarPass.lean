import Paper7.DNNFOriginalPublicBagTreePass

/-! Complete second pass, including both unary input headers, the whole
original tree, every clause/literal and the final list delimiter. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan OrdinarySource
open DefinitionalCNF

def tail (sizes : List ℕ):=Geometry.Token.single false::(sizes.flatMap Geometry.row++[.single false])

theorem tail_plain (sizes : List ℕ) (z : Geometry.Token) (in_ : z∈tail sizes) : Plain z:=by
  rcases List.mem_cons.mp in_ with rfl|rest
  · exact .single false
  rcases List.mem_append.mp rest with row|last
  · obtain ⟨n,_,h⟩:=List.mem_flatMap.mp row
    rcases List.mem_cons.mp h with rfl|body
    · exact .single true
    rcases List.mem_append.mp body with lit|end_
    · have eq:=List.eq_of_mem_replicate lit;subst z;exact .literal
    · obtain rfl:=List.mem_singleton.mp end_;exact .single false
  · obtain rfl:=List.mem_singleton.mp last;exact .single false

theorem plains (ts : List Geometry.Token) (legal : ∀z∈ts,Plain z) (pos base a w B : ℕ) (out : List RecordSource.Sym) (ha : a≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w 0 0 0 out) (ts.map .token)
      (bank (pos+(ts.map (part a)).sum) base a w 0 0 0 out):=by
  induction ts generalizing pos with
  | nil=>simpa using Fold.empty_pass generate (budget B) (bank pos base a w 0 0 0 out)
  | cons z rest ih=>
    have one:=plain z (legal z List.mem_cons_self) pos base a w B out ha
    have more:=ih (fun v h=>legal v (List.mem_cons_of_mem _ h)) (pos+part a z)
    simpa only [List.map_cons,List.sum_cons,List.singleton_append,Nat.add_assoc] using one.append more

theorem tree_fee (s : Shape V) (a : ℕ) : ((Geometry.tree s).map (part a)).sum=extent a s:=by
  induction s with
  | bag b=>simp [Geometry.tree,part,extent];omega
  | attach l r lh rh=>simp [Geometry.tree,part,extent,lh,rh,Nat.add_assoc]

theorem bags_fit (s : Shape V) (pos a : ℕ) : (entries a pos s).length≤extent a s:=by
  induction s generalizing pos with
  | bag b=>simp [entries,extent];omega
  | attach l r lh rh=>simp only [entries,List.length_append,extent];have h:=lh (pos+2);have i:=rh (pos+2+extent a l);omega

def cap (L a w : ℕ):=after L a w L+a+w+1

theorem second_pass (s : Shape V) (sizes : List ℕ) (a w : ℕ) :
    let ts:=Geometry.grammar s sizes
    let L:=(ts.map (part a)).sum
    let es:=entries a 0 s
    Fold.Bounded generate (budget (cap L a w)) (bank 0 L a w 0 0 0 []) (file a w ts)
      (bank L (after L a w es.length) a w 0 0 0 (Compare.file (allRows L a w es))) := by
  let ts:=Geometry.grammar s sizes
  let L:=(ts.map (part a)).sum
  let B:=cap L a w
  let es:=entries a 0 s
  let os:=Compare.file (allRows L a w es)
  have parts : extent a s+((tail sizes).map (part a)).sum=L:=by simp [L,ts,Geometry.grammar,tail,tree_fee]
  have limit : extent a s≤L:=by omega
  have nc : es.length≤L:=(bags_fit s 0 a).trans limit
  have room : after L a w es.length≤B:=by have m:=Nat.mul_le_mul_right (stepSize a w) nc;dsimp [B,cap,after];omega
  have ha : a≤B:=by dsimp [B,cap];omega
  have hw : w≤B:=by dsimp [B,cap];omega
  have root:=tree s 0 L a w L B [] (by omega) le_rfl room ha hw
  simp only [Nat.zero_add,List.nil_append] at root
  have forms:=plains (tail sizes) (tail_plain sizes) (extent a s) (after L a w es.length) a w B os ha
  rw [parts] at forms
  let init:=bank 0 L a w 0 0 0 []
  have cheap : 1+1≤budget B:=by have :=cushion B;omega
  have digits_ : Fold.Bounded generate (budget B) init [.digit] init:=Fold.single_pass (Does.skip init) cheap
  have slots_ : Fold.Bounded generate (budget B) init [.slot] init:=Fold.single_pass (Does.skip init) cheap
  have header:=(digits_.repeat_same a).append (slots_.repeat_same w)
  have full:=header.append (root.append forms)
  have items : file a w ts=(List.replicate a .digit++List.replicate w .slot)++((Geometry.tree s).map .token++(tail sizes).map .token):=by
    simp only [file,ts,Geometry.grammar,tail,List.map_append]
  change Fold.Bounded generate (budget B) init (file a w ts) (bank L (after L a w es.length) a w 0 0 0 os)
  rw [items]
  exact full

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.second_pass
