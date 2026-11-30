import Paper7.WordMultiTapePlacedState
import Paper7.CircuitLanguageTapeLayout

/-! Glue an arbitrary number of corresponding ports of two ordinary
tape or track banks. Every other sender slot is private and outside
the receiver range. The port tables are finite and executable. -/
namespace Paper7.WordSimulation.MultiTape.Placement.Shared

def receiver (e s : ℕ) : Layout e (e+s):=.prefix (by omega)
def wire (p : Layout a s) (q : Layout a e) (i : Fin s) : Fin (e+s):=
  (p.lookup i).elim (Fin.natAdd e i) (fun k=>(receiver e s).slot (q.slot k))

theorem receiver_val (i : Fin e) (s : ℕ): ((receiver e s).slot i).val=i.val:=rfl

theorem one_to_one (p : Layout a s) (q : Layout a e) : Function.Injective (wire p q):=by
  intro i j eq_
  cases pi:p.lookup i with
  | none=>
    cases pj:p.lookup j with
    | none=>apply Fin.ext;have v:=congrArg Fin.val eq_;simp [wire,pi,pj] at v;exact v
    | some r=>
      have v:=congrArg Fin.val eq_
      simp only [wire,pi,pj,Option.elim_none,Option.elim_some,Fin.coe_natAdd,receiver_val] at v
      have :=(q.slot r).isLt;omega
  | some l=>
    cases pj:p.lookup j with
    | none=>
      have v:=congrArg Fin.val eq_
      simp only [wire,pi,pj,Option.elim_none,Option.elim_some,Fin.coe_natAdd,receiver_val] at v
      have :=(q.slot l).isLt;omega
    | some r=>
      simp only [wire,pi,pj,Option.elim_some] at eq_
      have slots:=congrArg (receiver e s).lookup eq_
      rw [(receiver e s).lookup_slot,(receiver e s).lookup_slot] at slots
      have h:=congrArg q.lookup (Option.some.inj slots)
      rw [q.lookup_slot,q.lookup_slot] at h
      obtain rfl:=Option.some.inj h
      exact (p.slot_lookup i l pi).symm.trans (p.slot_lookup j l pj)

def sender (p : Layout a s) (q : Layout a e) : Layout s (e+s):=CircuitLanguages.Preparation.injectLayout _ (one_to_one p q)

theorem at_port (p : Layout a s) (q : Layout a e) (k : Fin a) :
    (sender p q).slot (p.slot k)=(receiver e s).slot (q.slot k):=by
  change wire p q (p.slot k)=_
  rw [wire,p.lookup_slot];rfl

theorem overlap (p : Layout a s) (q : Layout a e) (j : Fin e) :
    (sender p q).lookup ((receiver e s).slot j)=(q.lookup j).map p.slot:=by
  cases hits:q.lookup j with
  | some k=>
    have eq_:=q.slot_lookup j k hits
    rw [←eq_,←at_port,(sender p q).lookup_slot];rfl
  | none=>
    cases x:(sender p q).lookup ((receiver e s).slot j) with
    | none=>rfl
    | some i=>
      have at_ :=(sender p q).slot_lookup _ i x
      change wire p q i=(receiver e s).slot j at at_
      cases pi:p.lookup i with
      | none=>
        have v:=congrArg Fin.val at_
        simp only [wire,pi,Option.elim_none,Fin.coe_natAdd,receiver_val] at v
        have:=j.isLt;omega
      | some k=>
        have v:=congrArg Fin.val at_
        simp only [wire,pi,Option.elim_some,receiver_val] at v
        have same:q.slot k=j:=Fin.ext v
        have yes:=q.lookup_slot k
        rw [same,hits] at yes
        contradiction

end Paper7.WordSimulation.MultiTape.Placement.Shared
#print axioms Paper7.WordSimulation.MultiTape.Placement.Shared.overlap
