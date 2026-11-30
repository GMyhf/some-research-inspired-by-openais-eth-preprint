import Paper7.DNNFOriginalPublicArity

/-! The postorder stream carries enough information to locate both original
bags of every normalized edge record. A leaf pushes its fresh ordinal.
A join pops only its right child's ordinal, exposing the left child's
ordinal, which is also the parent bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
open OrdinarySource BitRows WordSimulation OrdinaryFile.Writer

inductive Row (w : ℕ) where
  | leaf (bag : ℕ)
  | edge (child : ℕ) (parent : Option ℕ) (slot : Fin w)
  | lift (parent : Option ℕ)
  | join (parent : ℕ)
  deriving DecidableEq

def stages (c : ℕ) (p : Option ℕ) : (n : ℕ)→n≤w→List (Row w)
  | 0,_=>[]
  | n+1,h=>stages c p n (by omega)++[.edge c p ⟨n,h⟩]

def bridge (w c : ℕ) (p : Option ℕ):=stages c p w le_rfl++[Row.lift p]

def ordinal : (s : Shape V)→ℕ→Site s→ℕ
  | .bag _,start,_=>start
  | .attach l _,start,.inl i=>ordinal l start i
  | .attach l r,start,.inr i=>ordinal r (start+leaves l) i

theorem first_ordinal (s : Shape V) (start : ℕ) : ordinal s start (topSite s)=start:=by
  induction s with | bag=>rfl | attach l _ hl _=>exact hl

def interior (w : ℕ) : Shape V→ℕ→List (Row w)
  | .bag _,start=>[.leaf start]
  | .attach l r,start=>
    let mid:=start+leaves l
    interior w l start++interior w r mid++bridge w mid (some start)++[.join start]

structure State where
  next : ℕ
  stack : List ℕ
  deriving DecidableEq

def step (w : ℕ) : Bool→State→List (Row w)×State
  | false,⟨b,ss⟩=>([.leaf b],⟨b+1,b::ss⟩)
  | true,⟨b,r::l::ss⟩=>(bridge w r (some l)++[.join l],⟨b,l::ss⟩)
  | true,⟨b,ss⟩=>([],⟨b,ss.tail⟩)

def scan (w : ℕ) : List Bool→State→List (Row w)×State
  | [],s=>([],s)
  | b::bs,s=>
    let h:=step w b s
    let t:=scan w bs h.2
    (h.1++t.1,t.2)

theorem append (w : ℕ) (xs ys : List Bool) (s : State) :
    scan w (xs++ys) s=let l:=scan w xs s;let r:=scan w ys l.2;(l.1++r.1,r.2):=by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>simp [scan,ih,List.append_assoc]

theorem from_postorder (s : Shape V) (w start : ℕ) (stk : List ℕ) :
    scan w (postorder s) ⟨start,stk⟩=(interior w s start,⟨start+leaves s,start::stk⟩):=by
  induction s generalizing start stk with
  | bag xs=>rfl
  | attach l r hl hr=>
    simp [postorder,append,hl,hr,scan,step,interior,leaves,Nat.add_assoc,List.append_assoc]

def generate (w : ℕ) (input : List Bool) :=
  let z:=scan w input ⟨0,[]⟩
  z.1++(z.2.stack.head?.elim [] (fun c=>bridge w c none))

theorem generated (w : ℕ) (s : Shape V) :
    generate w (postorder s)=interior w s 0++bridge w 0 none:=by
  simp [generate,from_postorder]
end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.generated
