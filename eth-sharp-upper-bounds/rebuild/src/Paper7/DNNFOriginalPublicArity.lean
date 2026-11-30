import Paper7.DNNFOriginalPublicTraversal

/-! A structural postorder program generates exactly the arities of the
normalized public record plan. Its one width loop before each join, and
its final width loop, are independent of all record data. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
open OrdinarySource BitRows WordSimulation

inductive Arity where | atom | unary | binary
  deriving DecidableEq

def encoded : Layout→List Arity
  | .leaf=>[.atom]
  | .one q=>encoded q++[.unary]
  | .two l r=>encoded l++encoded r++[.binary]

theorem encoded_length (t : Layout) : (encoded t).length=t.count := by
  induction t <;> simp_all [encoded,Layout.count,Nat.add_assoc]

def padding (w : ℕ) := List.replicate (w+1) Arity.unary
def fragment (w : ℕ) (b : Bool) := if b then padding w++[Arity.binary] else [.atom]
def normalize (w : ℕ) (xs : List Bool) := xs.flatMap (fragment w)++padding w

theorem slot_word (c p : Block I (Bank a w)) (q : RecordPlan I a w) (n : ℕ) (h : n≤w) :
    encoded (slotsPlan c p q n h).layout=encoded q.layout++List.replicate n .unary := by
  induction n with
  | zero=>simp [slotsPlan]
  | succ n ih=>
    change encoded (slotsPlan c p q n _).layout++[.unary]=_
    rw [ih (by omega),List.append_assoc,List.replicate_succ']

theorem bridge_word (c p : Block I (Bank a w)) (q : RecordPlan I a w) :
    encoded (bridgePlan c p q).layout=encoded q.layout++padding w := by
  change encoded (slotsPlan c p q w le_rfl).layout++[.unary]=_
  rw [slot_word,List.append_assoc,padding,List.replicate_succ']

theorem interior (s : Shape V) (data : Site s→SiteData I a w) :
    encoded (fromSites s data).layout=(postorder s).flatMap (fragment w) := by
  induction s with
  | bag b=>rfl
  | attach l r hl hr=>
    change (encoded (fromSites l _).layout++encoded (bridgePlan _ _ (fromSites r _)).layout)++[.binary]=_
    rw [bridge_word,hl,hr]
    simp [postorder,List.append_assoc,fragment]

theorem normalized_geometry (s : Shape V) (data : Site s→SiteData I a w) :
    encoded (originalPlan s data).layout=normalize w (postorder s) := by
  rw [originalPlan,bridge_word,interior]
  rfl

structure Link where
  first : Option ℕ
  second : Option ℕ
  deriving DecidableEq

def offsets : Layout→List Link
  | .leaf=>[⟨none,none⟩]
  | .one t=>offsets t++[⟨some 1,some 1⟩]
  | .two l r=>offsets l++offsets r++[⟨some (r.count+1),some 1⟩]

theorem offsets_length (t : Layout) : (offsets t).length=t.count := by
  induction t <;> simp_all [offsets,Layout.count,Nat.add_assoc]

def getSide (x : Link) (side : Bool) := if side then x.second else x.first

theorem indexed (t : Layout) (i : ℕ) (hi : i<t.count) (side : Bool) :
    getSide ((offsets t)[i]'((offsets_length t).symm ▸ hi)) side=(t.atIndex i).delta side := by
  induction t generalizing i with
  | leaf=>
    have : i=0:=by change i<1 at hi;omega
    subst i;cases side <;> rfl
  | one t ih=>
    by_cases h : i<t.count
    · simp only [offsets,List.getElem_append_left ((offsets_length t).symm ▸ h),Layout.atIndex,if_pos h]
      exact ih i h
    · have eq : i=t.count:=by change i<t.count+1 at hi;omega
      subst i
      simp only [offsets,Layout.atIndex,lt_self_iff_false,if_false,List.getElem_append_right (offsets_length t).le,
        offsets_length,Nat.sub_self,List.getElem_cons_zero,Layout.delta,getSide,ite_self]
  | two l r hl hr=>
    by_cases first : i<l.count
    · have x : i<(offsets l++offsets r).length:=by simp [offsets_length];omega
      simp only [offsets,List.getElem_append_left x,List.getElem_append_left ((offsets_length l).symm ▸ first),
        Layout.atIndex,if_pos first]
      exact hl i first
    · by_cases second : i<l.count+r.count
      · have x : i<(offsets l++offsets r).length:=by simpa [offsets_length] using second
        have past : (offsets l).length ≤ i:=by rw [offsets_length];omega
        simp only [offsets,List.getElem_append_left x,List.getElem_append_right past,offsets_length,Layout.atIndex,
          if_neg first,if_pos second]
        exact hr (i-l.count) (by omega)
      · have eq : i=l.count+r.count:=by change i<l.count+r.count+1 at hi;omega
        subst i
        have past : (offsets l++offsets r).length≤l.count+r.count:=by simp [offsets_length]
        simp only [offsets,List.getElem_append_right past,List.length_append,offsets_length,Nat.sub_self,
          List.getElem_cons_zero,Layout.atIndex,if_neg first,lt_self_iff_false,if_false,Layout.delta,getSide]
        cases side <;> rfl

def shift (tag : Arity) (ss : List ℕ) : Link×List ℕ :=
  match tag,ss with
  | .atom,_=>(⟨none,none⟩,1::ss)
  | .unary,k::ks=>(⟨some 1,some 1⟩,(k+1)::ks)
  | .binary,q::p::more=>(⟨some (q+1),some 1⟩,(p+q+1)::more)
  | _,_=>(⟨none,none⟩,[])

def traverse : List Arity→List ℕ→List Link×List ℕ
  | [],s=>([],s)
  | a::xs,s=>
    let now:=shift a s
    let rest:=traverse xs now.2
    (now.1::rest.1,rest.2)

theorem traverse_append (xs ys : List Arity) (stack : List ℕ) :
    traverse (xs++ys) stack=
      let p:=traverse xs stack
      let q:=traverse ys p.2
      (p.1++q.1,q.2) := by
  induction xs generalizing stack with
  | nil=>rfl
  | cons a xs ih=>simp [traverse,ih]

theorem offset_scan (t : Layout) (stack : List ℕ) :
    traverse (encoded t) stack=(offsets t,t.count::stack) := by
  induction t generalizing stack with
  | leaf=>rfl
  | one t ih=>simp [encoded,traverse_append,ih,traverse,shift,offsets,Layout.count]
  | two l r hl hr=>simp [encoded,traverse_append,hl,hr,traverse,shift,offsets,Layout.count]

theorem actual_offsets (s : Shape V) (data : Site s→SiteData I a w) :
    let t:=(originalPlan s data).layout
    traverse (normalize w (postorder s)) [] = (offsets t,[t.count]) := by
  rw [←normalized_geometry s data]
  exact offset_scan _ []

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.indexed
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.actual_offsets
