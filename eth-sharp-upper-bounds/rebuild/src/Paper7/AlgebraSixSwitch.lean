import Paper7.AlgebraFixedSwitch

/-! Two five-edge paths on six actual vertices. Their designated
forward and backward arc permissions have no endpoints in common. -/

namespace Paper7.SixSwitch
open Equiv Equiv.Perm
open scoped Classical BigOperators

structure Blocks (B V:Type) where
  port:B×Fin 6 ↪ V
  tour:Perm V
  next_in:∀b (i:Fin 5),tour (port (b,i.castSucc))=port (b,i.succ)
  spanning:tour.IsCycleOn Set.univ

variable {B V:Type} [Fintype B] [DecidableEq B] [DecidableEq V] (S:Blocks B V)
abbrev v (b:B) (j:Fin 6):=S.port (b,j)

def reverse : Perm (Fin 6) where
  toFun:=![0,4,3,2,1,5]
  invFun:=![0,4,3,2,1,5]
  left_inv:=by decide
  right_inv:=by decide

def order (β:Bool):Perm (Fin 6):=if β then reverse else Equiv.refl _
def position (β:Bool) (i:Fin 5):Fin 5:=if β then ![0,4,3,2,1] i else i
def dest (i:Fin 5) (β:Bool):Fin 6:=if β then ![4,5,1,2,3] i else i.succ

theorem start_position : ∀β i,order β (position β i).castSucc=i.castSucc := by decide
theorem next_position : ∀β i,order β (position β i).succ=dest i β := by decide
theorem tails_move : ∀i β,i.castSucc≠dest i β := by decide
theorem local_choices : ∀f:Fin 5→Bool,Function.Injective (fun i=>dest i (f i)) → ∀i,f i=f 0 := by decide

def twist (x:B→Bool):Perm V:=Perm.viaFintypeEmbedding (Equiv.prodCongrRight (fun b=>order (x b))) S.port

omit [DecidableEq B] in
theorem twist_port (x:B→Bool) (b:B) (j:Fin 6):twist S x (v S b j)=v S b (order (x b) j):=
  Perm.viaFintypeEmbedding_apply_image ..

def Other (y:V):=∀b (i:Fin 5),y≠v S b i.castSucc
def Fixed (y:V):=∀b (j:Fin 4),y≠v S b j.succ.castSucc

omit [DecidableEq B] in
theorem twist_fixed (x:B→Bool) (y:V) (h:Fixed S y):twist S x y=y:=by
  by_cases inRange:y∈Set.range S.port
  · obtain ⟨⟨b,i⟩,rfl⟩:=inRange
    change twist S x (v S b i)=v S b i;rw [twist_port]
    have fixed:∀j:Fin 4,i≠j.succ.castSucc:=fun j e=>h b j (congrArg (v S b) e)
    apply congrArg (v S b)
    exact (by decide : ∀(b:Bool) (i:Fin 6),(∀j:Fin 4,i≠j.succ.castSucc) → order b i=i) (x b) i fixed
  · exact Perm.viaFintypeEmbedding_apply_notMem_range _ _ inRange

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem output_fixed {y:V} (h:Other S y):Fixed S (S.tour y):=by
  intro b j eq;exact h b j.castSucc (S.tour.injective (eq.trans (S.next_in b j.castSucc).symm))

def route (x:B→Bool) := twist S x*S.tour*(twist S x)⁻¹

omit [DecidableEq B] in
theorem route_spans (x:B→Bool):(route S x).IsCycleOn Set.univ:=by
  simpa [route,Set.image_univ] using S.spanning.conj (g:=twist S x)

omit [DecidableEq B] in
theorem on_twist (x:B→Bool) (y:V):route S x (twist S x y)=twist S x (S.tour y):=by simp [route,Perm.mul_apply]

omit [DecidableEq B] in
theorem step (x:B→Bool) (b:B) (i:Fin 5):
    route S x (v S b i.castSucc)=v S b (dest i (x b)):=by
  have z:=on_twist S x (v S b (position (x b) i).castSucc)
  rw [twist_port,S.next_in,twist_port,start_position,next_position] at z;exact z

omit [DecidableEq B] in
theorem connector (x:B→Bool) (y:V) (h:Other S y):route S x y=S.tour y:=by
  have a:=on_twist S x y
  rw [twist_fixed S x y (fun b j=>h b j.succ),twist_fixed S x _ (output_fixed S h)] at a
  exact a

def edge (u w:V):=(∀b (i:Fin 5),u=v S b i.castSucc→ w=v S b (dest i false) ∨ w=v S b (dest i true)) ∧
  (Other S u→w=S.tour u)

omit [DecidableEq B] in
theorem permitted (x:B→Bool) (u:V):edge S u (route S x u):=by
  refine ⟨?_,connector S x u⟩
  rintro b i rfl;rw [step];cases x b <;> simp

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem vertex_inj (b:B) : Function.Injective (v S b):=fun _ _ e=>congrArg Prod.snd (S.port.injective e)

def flag (f:Perm V) (b:B) (i:Fin 5) := decide (f (v S b i.castSucc)=v S b (dest i true))
def read (f:Perm V) (b:B):=flag S f b 0

omit [DecidableEq B] in
theorem read_route (x:B→Bool):read S (route S x)=x:=by
  funext b;unfold read flag;rw [step]
  cases e:x b
  · exact decide_eq_false (fun h=>(by decide:dest 0 false≠dest 0 true) (vertex_inj S b h))
  · exact decide_eq_true rfl

omit [Fintype B] [DecidableEq B] in
theorem classified (f:Perm V) (ok:∀u,edge S u (f u)) (b:B) (i:Fin 5):
    f (v S b i.castSucc)=v S b (dest i (read S f b)):=by
  have ar (j:Fin 5):f (v S b j.castSucc)=v S b (dest j (flag S f b j)):=by
    by_cases yes:f (v S b j.castSucc)=v S b (dest j true)
    · simpa only [flag,decide_eq_true yes] using yes
    · simpa only [flag,decide_eq_false yes] using ((ok _).1 b j rfl).resolve_right yes
  have inj:Function.Injective (fun j=>dest j (flag S f b j)):=by
    intro j z e
    have he:=f.injective ((ar j).trans ((congrArg (v S b) e).trans (ar z).symm))
    exact Fin.castSucc_inj.mp (vertex_inj S b he)
  have eq:=local_choices (flag S f b) inj i
  exact (ar i).trans (congrArg (fun β=>v S b (dest i β)) eq)

omit [DecidableEq B] in
theorem reconstructed (f:Perm V) (ok:∀u,edge S u (f u)):route S (read S f)=f:=by
  apply Equiv.ext;intro u
  by_cases other:Other S u
  · exact (connector S _ u other).trans ((ok u).2 other).symm
  · simp only [Other,not_forall,not_not] at other
    obtain ⟨b,i,rfl⟩:=other;exact (step S _ b i).trans (classified S f ok b i).symm

def tail (β:Bool):Fin 5:=if β then 4 else 1
def head (β:Bool):Fin 6:=if β then 3 else 2

theorem disjoint : (tail false).castSucc≠(tail true).castSucc ∧ (tail false).castSucc≠head true ∧
    head false≠(tail true).castSucc ∧ head false≠head true := by decide

omit [DecidableEq B] in
theorem chosen (x:B→Bool) (b:B) (β:Bool):
    route S x (v S b (tail β).castSucc)=v S b (head β) ↔ x b=β:=by
  rw [step,(vertex_inj S b).eq_iff]
  exact (by decide : ∀a b,dest (tail b) a=head b ↔ a=b) (x b) β

def enabled (sign:B→Bool→Bool) (u w:V):=edge S u w ∧
  ∀b β,u=v S b (tail β).castSucc → w=v S b (head β) → sign b β=true

omit [DecidableEq B] in
theorem accepts (sign:B→Bool→Bool) (x:B→Bool):
    (∀u,enabled S sign u (route S x u)) ↔ ∀b,sign b (x b)=true:=by
  constructor
  · intro ok b
    exact (ok _).2 b (x b) rfl ((chosen S x b _).mpr rfl)
  · intro ok u;refine ⟨permitted S x u,?_⟩
    rintro b β rfl e;rw [←(chosen S x b β).mp e];exact ok b

def paths (sign:B→Bool→Bool):
    (∀b,{β:Bool // sign b β=true}) ≃ {f:Perm V // (∀u,enabled S sign u (f u)) ∧ f.IsCycleOn Set.univ} where
  toFun x:=⟨route S (fun b=>(x b).val),(accepts S sign _).mpr (fun b=>(x b).property),route_spans _ _⟩
  invFun f:=fun b=>⟨read S f.val b,by
    have re:=reconstructed S f.val (fun u=>(f.property.1 u).1)
    exact (accepts S sign (read S f.val)).mp (by rw [re];exact f.property.1) b⟩
  left_inv x:=by funext b;apply Subtype.ext;exact congrFun (read_route _ _) b
  right_inv f:=Subtype.ext (reconstructed _ _ (fun u=>(f.property.1 u).1))

#print axioms local_choices
#print axioms route_spans
#print axioms classified
#print axioms disjoint
#print axioms paths
end Paper7.SixSwitch
