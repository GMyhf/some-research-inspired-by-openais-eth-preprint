import Paper7.NativeDfsExtensionPriceForms
/-! The finitely many physically emitted instructions have one uniform
source/event byte and local execution bound at every reached mesh state. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Space
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive (wrap)
open NativeDfsActive.Storage (Small)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Contour Physical
attribute [local irreducible] NativeDfsActive.Storage.Small NativeDfsOrigin.Table.recordFile
set_option maxHeartbeats 180000
attribute [local irreducible] NativeDfsActive.Parent.file NativeDfsActive.Parent.rooted NativeDfsActive.NodePoint.file NativeDfsActive.NodePoint.bank NativeDfsExtension.data NativeDfsExtension.samples NativeDfsExtension.sample NativeDfsExtension.probeValue NativeDfsExtension.Contour.VisitPlan.acc NativeDfsActive.Control.prefixValue
theorem messages (node:Routine):∃A e:ℕ,∀i:Fin 9,∀x:(form i).Arg,∀M T W:ℕ,
    A*((form i).base x+1)^e≤M→Controller.Permit program node M T W ((form i).src x) ((form i).out x):=by
  classical
  choose B f fit using fun i:Fin 9=>coefficients (form i).short
  let b:=Finset.univ.sup B;let k:=Finset.univ.sup f
  obtain ⟨engine,R,r,kernel⟩:=Controller.kernel program node
  have poly_:PolyBound (fun N=>b*(N+1)^k+R*(b*(N+1)^k+1)^r):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,poly⟩:=poly_;refine ⟨A,e,?_⟩;intro i x M T W room
  let F:=form i;let n:=F.base x
  have src:(F.src x).length≤b*(n+1)^k:=(fit i x).trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ i)) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Finset.le_sup (Finset.mem_univ i))))
  have bound:=poly n
  have tr:=F.step node x
  obtain ⟨v,hv,ret⟩:=kernel tr
  have bytes: (F.out x).code.length≤(F.src x).length+v:=returned_length ret
  have mono:=Nat.mul_le_mul_left R (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) r)
  change v≤R*((F.src x).length+1)^r+0 at hv
  change A*(n+1)^e≤M at room
  change b*(n+1)^k+R*(b*(n+1)^k+1)^r≤A*(n+1)^e at bound
  change Controller.Permit program node M T W (F.src x) (F.out x)
  exact ⟨by omega,by omega,0,Nat.zero_le _,0,Nat.zero_le _,tr⟩



attribute [local irreducible] NativeDfsActive.wrap Physical.Cursor.source Physical.Cursor.event Physical.Cursor.pending Physical.Group.source Physical.Group.event Physical.Answer.body Physical.Answer.event Physical.Address.source Physical.Address.event

theorem active_words (node:Routine):∃A e:ℕ,∀(z:MeshPlan) (vs:z.V) (done_ todo:List z.p.points),z.p.order=done_++todo→
    ∀M T W:ℕ,A*(z.p.rooted.length+z.field.e+1)^e≤M→FrameSteps (Controller.Permit program node M T W) z vs todo (done_.flatMap (z.entries vs)):=by
  obtain ⟨A,e,paid⟩:=messages node
  refine ⟨A,e,?_⟩;intro z vs done_ todo order M T W room
  have sizes:=congrArg List.length order
  rw [List.length_append] at sizes
  let r:Part:=⟨z,vs,done_,todo,by omega,by omega⟩
  refine ⟨paid 0 r M T W room,?_,?_,fun _=>paid 1 r M T W room⟩
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩;let m:Mark:=⟨tail,t⟩
    refine ⟨fun i hi=>paid 3 (ProbeAt.mk m i hi) M T W room,?_,fun j=>paid 4 (CursorAt.mk m j 0) M T W room⟩
    intro j;refine ⟨fun i _=>paid 5 (CursorAt.mk m j i) M T W room,?_,?_⟩
    · intro i _ hit
      let c:=CursorAt.mk m j i;let a:=c.v.select_ i hit
      change GroupSteps _ (c.v.ticket a) c.frame.pending (c.vs a)
      intro g;let p:=GroupAt.mk c a g
      exact ⟨paid 6 p M T W room,paid 7 p M T W room⟩
    · intro i _ hit;let c:=CursorAt.mk m j i
      exact paid 8 (GroupAt.mk c (c.v.select_ i hit) 0) M T W room
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩
    exact paid 2 (Mark.mk tail t) M T W room

end Paper7.NativeDfsExtension.Space
