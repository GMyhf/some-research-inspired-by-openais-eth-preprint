import Paper7.BackdoorPhysicalLeafPortSeed

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
open TrackChart CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Placement
open RankReduction.Physical

def chart (t:Fin k):Plan k 10:=
  ⟨Equiv.swap (zeroTape t) t,fun i=>if i.val=0 then Equiv.swap (1:Fin 10) 3 else Equiv.refl _⟩
theorem located (t i:Fin k):(chart t).tape i=t ↔ i.val=0:=by
  have src:(chart t).tape (zeroTape t)=t:=Equiv.swap_apply_left ..
  constructor
  · intro eq;exact congrArg Fin.val ((chart t).tape.injective (eq.trans src.symm))
  · intro eq;have same:i=zeroTape t:=Fin.ext eq;exact (congrArg (chart t).tape same).trans src
theorem swapped (x:Input) (z:ℤ) (h:Fin 10):fields 0 3 ((Equiv.swap (1:Fin 10) 3) h) x z=fields 0 1 h x z:=by
  by_cases z0:h=0
  · subst h;rfl
  by_cases z1:h=1
  · subst h;rfl
  by_cases z3:h=3
  · subst h;rfl
  rw [Equiv.swap_apply_of_ne_of_ne z1 z3];simp only [fields,z0,z1,z3,if_false]

theorem raw_word (ctrl:Fin q→Bool) (x:Input) (i:Fin k) (z:ℤ) (h:Fin 10):
    (TrackPairs.raw (k:=k) (b:=5) ctrl x).tape i z h=if i.val=0 then fields 0 1 h x z else false:=by
  by_cases row_:i.val=0
  · rw [if_pos row_]
    by_cases neg:z<0
    · simp [fields,TrackPairs.raw,RawWriter.sourceCell,neg,show ¬0≤z by omega]
    · have non:0≤z:=by omega
      by_cases len:z.toNat<x.1
      · simp only [TrackPairs.raw,non,len,row_,and_self,dif_pos,fields,RawWriter.sourceCell,neg,if_false]
        have z1:h.val=1 ↔ h=1:=⟨fun eq=>Fin.ext eq,fun eq=>congrArg Fin.val eq⟩
        by_cases hd:h=0
        · subst h;rfl
        by_cases hm:h=1
        · subst h;rfl
        simp [hd,hm];exact fun eq=>hm (z1.mp eq)
      · simp [fields,RawWriter.sourceCell,TrackPairs.raw,row_,neg,len]
  · simp [TrackPairs.raw,row_]

theorem start (F:Family 2) (D:Decider) (a:Fin D.k) (x:Input):
    media (chart (front F D a)) (begin_ F D a x)=TrackPairs.raw (k:=tapes F D.k) (b:=5) (begin_ F D a (Fields.word [])).register x:=by
  let t:=front F D a;let p:=chart t;let J:=begin_ F D a x;let ctrl:=(begin_ F D a (Fields.word [])).register
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;change J.head (p.tape i)=0
    have hf:=EntryExtract.zero_heads (Relay.Chain.output F D.k) (0:Fin 8) (Relay.Chain.boot F a (D.initial x)) (by
      intro j;change ((Relay.Chain.send F a).lookup j).elim 0 (D.initial x).head=0;cases (Relay.Chain.send F a).lookup j <;>rfl) (p.tape i)
    exact hf
  · funext i z h;change J.tape (p.tape i) z (p.track i h)=(TrackPairs.raw (b:=5) ctrl x).tape i z h
    rw [raw_word];have cell_:=original F D a x (p.tape i) z (p.track i h)
    change J.tape (p.tape i) z (p.track i h)=if p.tape i=t then _ else false at cell_
    by_cases initial:i.val=0
    · rw [cell_,if_pos ((located t i).2 initial),if_pos initial]
      change fields 0 3 ((if i.val=0 then Equiv.swap (1:Fin 10) 3 else Equiv.refl _) h) x z=_
      rw [if_pos initial];exact swapped x z h
    · rw [cell_,if_neg (fun eq=>initial ((located t i).1 eq)),if_neg initial]

end Paper7.QuadraticVerifier.BackdoorCount.LeafPorts
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafPorts.start

