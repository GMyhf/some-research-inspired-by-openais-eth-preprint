import Paper7.OrdinaryMenuArtificialFamilies

/-! The graph-only marker selection scans physical row and column names
and computes its actual two-way conditional trials. Each trial score
and every intervening partial sum have a public signed word bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuMarkers.Families
open NativeNetwork NativePackets NativeShadow NativeMesh ModeLabels AllNodes FourCloneMoment
open OrdinaryMenuCells.Schedule
open scoped Classical BigOperators
variable {R S:Type} [CommRing R] [CommRing S] {n:ℕ} {N:Net R} {bits:Fin n→Bool}
  (G:Frozen S (host N bits))
private theorem wires:Fintype.card (host N bits).E=M N n:=by
  change Fintype.card (N.E⊕Fin n)=_
  simp [M]
def objective:=terms (fun j=>(query G j).size) (sheets G)
def rowScans (q:Query (r:=64) G.F):ℕ:=∑v:Site G.F q.O q.g,(columns G.F q.O q.g v.1).length
variable (large:cutoff 0≤M N n) (clock:G.a=dimension (M N n))
include large clock in
private theorem bounds:number_ G≤M N n ∧ 2^G.a≤M N n:=by
  have hi:1024*((2*2^G.a)*64)*64^2≤M N n:=by simpa only [clock] using (at_size large).2.1
  have count_:=count G
  change number_ G≤(2*2^G.a)*64 at count_
  omega
include large clock in
theorem columns_visited:(∑j:Fin (number_ G),rowScans G (query G j))≤(M N n)^3:=by
  have h:=bounds G large clock
  have one (q:Query (r:=64) G.F):rowScans G q≤(M N n)^2:=by
    have row_:Fintype.card (Site G.F q.O q.g)≤M N n:=(Fintype.card_le_of_injective _ (left_injective G.F q.O q.g)).trans_eq (wires (N:=N) (bits:=bits))
    unfold rowScans
    calc _≤∑_:Site G.F q.O q.g,M N n:=Finset.sum_le_sum (fun i _=>(visits G.F q.O q.g i.1).trans h.2)
         _=Fintype.card (Site G.F q.O q.g)*(M N n):=by simp
         _≤(M N n)^2:=by rw [pow_two];exact Nat.mul_le_mul_right _ row_
  calc _≤∑_:Fin (number_ G),(M N n)^2:=Finset.sum_le_sum (fun j _=>one (query G j))
       _=(number_ G)*(M N n)^2:=by simp
       _≤(M N n)^3:=(Nat.mul_le_mul_right _ h.1).trans_eq (pow_succ' (M N n) 2).symm
include large clock in
theorem entries:(objective G).length≤(M N n)^3:=by
  have one (j:Fin (number_ G)):(query G j).size≤M N n:=(query G j).wire_size.trans_eq (wires (N:=N) (bits:=bits))
  rw [objective,paid_terms]
  calc _≤∑_:Fin (number_ G),(M N n)^2:=Finset.sum_le_sum (fun j _=>by rw [pow_two];exact Nat.mul_le_mul (one j) (one j))
       _=(number_ G)*(M N n)^2:=by simp
       _≤(M N n)^3:=(Nat.mul_le_mul_right _ (bounds G large clock).1).trans_eq (pow_succ' (M N n) 2).symm
include large clock in
theorem score_bits (seed:Conditional.Seed n 2) (ls:List (Conditional.Term n 2 4))
    (part:ls.Sublist (objective G)):
    1+Nat.clog 2 ((Conditional.score ls seed).natAbs+1)≤1+Nat.clog 2 (256*(M N n)^3+1):=by
  have low:=partial_cost (fun j=>(query G j).size) (sheets G) seed ls (fun _ mem=>part.subset mem)
  rw [←Int.natCast_natAbs] at low
  have a:(Conditional.score ls seed).natAbs≤256*ls.length:=by exact_mod_cast low
  have len:=part.length_le.trans (entries G large clock)
  exact Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.add_le_add_right (a.trans (Nat.mul_le_mul_left _ len)) 1)) 1
include large clock in
theorem search:(literalRun G).1=(fun i=>some (chosen G i)) ∧
    (literalRun G).2≤1+(M N n)*(6+4*(1+40*(M N n)^3)):=by
  have one: n≤M N n:=Nat.le_add_left _ _
  have vol:(number_ G)*(M N n)^2≤(M N n)^3:=
    (Nat.mul_le_mul_right _ (bounds G large clock).1).trans_eq (pow_succ' (M N n) 2).symm
  constructor
  · exact same_vector G
  · apply (layout_work G).trans
    gcongr
end Paper7.OrdinaryMenuMarkers.Families
#print axioms Paper7.OrdinaryMenuMarkers.Families.columns_visited
#print axioms Paper7.OrdinaryMenuMarkers.Families.entries
#print axioms Paper7.OrdinaryMenuMarkers.Families.score_bits
#print axioms Paper7.OrdinaryMenuMarkers.Families.search
