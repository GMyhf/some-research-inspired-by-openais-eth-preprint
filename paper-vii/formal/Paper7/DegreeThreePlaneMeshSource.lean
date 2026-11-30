import Paper7.DegreeThreePlaneMeshBox
import Paper7.DegreeThreePlaneSwapSource

/-! The 92 real segments of the figure-eight swap and the four
straight directed rails fit measured panels. Consecutive panels
can be combined at their drawn port coordinates. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
namespace Mesh
namespace Layout
variable {V E:Type}
def lines (G:Graph V E) (p:V→Point) (inj:Function.Injective p) (dist:∀e,G.src e≠G.dst e)
    (clear:∀e v,boxed (p (G.src e)) (p (G.dst e)) (p v)→atEdge G e v)
    (safe:∀e f,e≠f→simpleGuard G p e f):Layout E where
  vertex v:=∃x,p x=v
  s e:=p (G.src e)
  d e:=p (G.dst e)
  endpoints e:=⟨⟨_,rfl⟩,⟨_,rfl⟩,fun eq=>dist e (inj eq)⟩
  clear:=by
    rintro e _ ⟨x,rfl⟩ h;exact (clear e x (on_integer h)).imp (congrArg (real∘p)) (congrArg (real∘p))
  separate:=by
    intro e f ne pt a b
    let D:=straight G p inj dist clear safe
    let i:Arc D.bends:=⟨e,0⟩;let j:Arc D.bends:=⟨f,0⟩
    have eq:=D.noCross i j (fun hit=>ne (congrArg Sigma.fst hit)) pt a b
    obtain ⟨v,hit,hit',rfl⟩:=eq
    exact ⟨hit.imp (congrArg (real∘D.pos)) (congrArg (real∘D.pos)),hit'.imp (congrArg (real∘D.pos)) (congrArg (real∘D.pos))⟩
end Layout
namespace Rails
def point (v:Fin 8):Point:=(if v.val<4 then 0 else 900,20+20*(v.val%4:ℕ))
def graph:Graph (Fin 8) (Fin 4):=⟨fun e=>if e.val%2=0 then Fin.natAdd 4 e else e.castAdd 4,
  fun e=>if e.val%2=0 then e.castAdd 4 else Fin.natAdd 4 e⟩
private theorem at_:∀e v,boxed (point (graph.src e)) (point (graph.dst e)) (point v)→atEdge graph e v:=by decide
private theorem safe:∀e f,e≠f→simpleGuard graph point e f:=by decide
def bank:=Layout.lines graph point (by decide) (by decide) at_ safe

theorem left_:Layout.Above bank .x 0 where
  bound:=by rintro _ ⟨v,rfl⟩;exact (by decide : ∀i:Fin 8,0≤(point i).1) v
  strict:=by exact (by decide : ∀i,0<(point (graph.src i)).1 ∨ 0<(point (graph.dst i)).1)
theorem right_:Layout.Below bank .x 900 where
  bound:=by rintro _ ⟨v,rfl⟩;exact (by decide : ∀i:Fin 8,(point i).1≤900) v
  strict:=by exact (by decide : ∀i,(point (graph.src i)).1<900 ∨ (point (graph.dst i)).1<900)

def box:Box 900 400:=⟨Fin 4,bank,left_,right_,
  ⟨by rintro _ ⟨v,rfl⟩;exact (by decide : ∀i:Fin 8,0≤(point i).2) v,
    fun e=>.inl ((by decide : ∀i:Fin 8,0<(point i).2) (graph.src e))⟩,
  ⟨by rintro _ ⟨v,rfl⟩;exact (by decide : ∀i:Fin 8,(point i).2≤400) v,
    fun e=>.inl ((by decide : ∀i:Fin 8,(point i).2<400) (graph.src e))⟩⟩
end Rails
namespace Swap
open SwapTile
def mat:=Layout.drawing placement
private theorem bounds (v:Fin 80):0≤(point v).1 ∧ (point v).1≤900 ∧ 0<(point v).2 ∧ (point v).2<800:=by
  exact (by decide : ∀i:Fin 80,0≤(point i).1 ∧ (point i).1≤900 ∧ 0<(point i).2 ∧ (point i).2<800) v
private theorem faces (e:Fin 92):((0<(point (segments.src e)).1 ∨ 0<(point (segments.dst e)).1) ∧
    ((point (segments.src e)).1<900 ∨ (point (segments.dst e)).1<900)):=by
  exact (by decide : ∀i:Fin 92,((0<(point (segments.src i)).1 ∨ 0<(point (segments.dst i)).1) ∧
    ((point (segments.src i)).1<900 ∨ (point (segments.dst i)).1<900))) e

def box:Box 900 800:=by
  refine ⟨_,mat,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨v,rfl⟩;exact (bounds (position v)).1
  · intro i;have h:=(faces (number i)).1;rw [(ends i).1,(ends i).2] at h;exact h
  · rintro _ ⟨v,rfl⟩;exact (bounds (position v)).2.1
  · intro i;have h:=(faces (number i)).2;rw [(ends i).1,(ends i).2] at h;exact h
  · rintro _ ⟨v,rfl⟩;exact (bounds (position v)).2.2.1.le
  · intro i;exact .inl (bounds (position (start graph bends i))).2.2.1
  · rintro _ ⟨v,rfl⟩;exact (bounds (position v)).2.2.2.le
  · intro i;exact .inl (bounds (position (start graph bends i))).2.2.2
end Swap
end Mesh
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Swap.box
