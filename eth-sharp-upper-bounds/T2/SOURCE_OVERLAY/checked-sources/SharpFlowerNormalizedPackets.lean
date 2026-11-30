import SharpFlowerNormalizeChildren
import SharpFlowerRawNonempty

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

namespace WinnerRaw
variable {k : ℕ}
def children (x : WinnerRaw k) : NormalizeChildren :=
  let y:=x.data.scan
  ⟨y.n,x.w.fuel-1,y.acc false y.rows.length,y.acc true y.rows.length,
    x.positive_pair.1,x.positive_pair.2⟩

theorem normalized_reader (k : ℕ) :
    Prints (WinnerRaw.output (k:=k)) (fun x=>x.children.input) := by
  let s := WinnerRaw.output (k:=k)
  have p : Prints s (fun x=>tally (x.w.fuel-1)) := fst_ _ _
  have q : Prints s (fun x=>x.data.scan.state x.data.scan.rows.length) := snd_ _ _
  exact p.both q.second.second.second

/-- Actual winner report→raw child materialization→native normalization
of both children→proper-fuel compact packets, in one ordinary run. -/
theorem actual_normalized_packets (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : WinnerRaw k→ℕ,
      ∀ x : WinnerRaw k,
        ∃ t≤T x, FileCall.Returns Z o (Fields.word x.input) (Fields.word x.children.output) t (W x) := by
  obtain ⟨D,d,C,c,B,b,A,a,K,e,go⟩ := actual_join k
  obtain ⟨N,n,T,W,finish⟩ := NormalizeChildren.both_children
  obtain ⟨R,r,H,h,pre⟩ := forward (normalized_reader k) N n
  let rawBudget (x : WinnerRaw k) :=
    let y:=x.data.scan
    C*(x.input.length+(y.state y.rows.length).length+1)^c+
      B*(x.data.input.length+1)^b+1+
      K*((y.state 0).length+(y.state y.rows.length).length+1)^e+
      spent y.state (fun j=>A*((false::y.state j).length+1)^a) y.rows.length
  let rawCap (x : WinnerRaw k) :=
    let y:=x.data.scan
    C*(x.input.length+(y.state y.rows.length).length+1)^c+
      max (B*(x.data.input.length+1)^b)
        (max (K*((y.state 0).length+(y.state y.rows.length).length+1)^e)
          (spaceAt y.state (fun j=>A*((false::y.state j).length+1)^a) y.rows.length))
  let prep (x : WinnerRaw k) := H*(x.output.length+1)^h
  refine ⟨call D d R,slot d r,
    fun x=>rawBudget x+1+prep x+1+T x.children,
    fun x=>max (rawCap x) (max (prep x) (W x.children)),?_⟩
  intro x
  obtain ⟨u,hu,raw⟩ := go x
  obtain ⟨v,hv,finished⟩ := finish x.children
  obtain ⟨s,hs,folded⟩ := pre x (Fields.word x.children.output) v _ finished
  obtain ⟨t,ht,out⟩ := FileCall.executed D d R r _ _ _ u s _ _ raw folded
  refine ⟨t,?_,out⟩
  change u≤rawBudget x at hu
  change s≤prep x+1+v at hs
  change t≤rawBudget x+1+prep x+1+T x.children
  omega

theorem packets_semantic (x : WinnerRaw k) :
    x.children.fuel+1=x.w.fuel ∧ x.children.fuel<x.w.fuel ∧
    (x.children.a.acc x.children.a.rows.length).Nodup ∧
    (x.children.b.acc x.children.b.rows.length).Nodup ∧
    ∀ C : Finset (Fin x.data.scan.n),
      (C∈x.children.a.acc x.children.a.rows.length ↔
        C∈x.data.scan.acc false x.data.scan.rows.length ∧
          ∀ D∈x.data.scan.acc false x.data.scan.rows.length, ¬D ⊂ C) ∧
      (C∈x.children.b.acc x.children.b.rows.length ↔
        C∈x.data.scan.acc true x.data.scan.rows.length ∧
          ∀ D∈x.data.scan.acc true x.data.scan.rows.length, ¬D ⊂ C) := by
  exact ⟨x.fuel_exact.1,x.fuel_exact.2,x.children.semantic⟩

end WinnerRaw
#print axioms WinnerRaw.actual_normalized_packets
end ETHSharpOuter.SparseDfs.Flower


