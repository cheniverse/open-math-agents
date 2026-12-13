import OMAReductions.R_oeis_a162657_R1_H2_R2_H2_R1

/-!
# The four exceptional shifts at base 11

Credit: @cheniverse with GPT-6.3 Astra (Codex).
Each of these four primes divides S(11,28). For 1933 and 45319
a multiplier reverses the direction of the shift. For 1623931
and 55527473 we vary the total shift so that the extended quotient
receives exactly one copy of the prime. All exponents are unbounded.

Every arithmetic certificate is checked in the kernel. The prime lookup
tables are proved from 2 by the Lucas criterion. A certificate search
and its factorization software are not part of the trusted computation.
-/

namespace A162657
open ArithmeticFunction

def Realized (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/78bdd3a49ef377d09f6757d5b250831fd847fc37/reductions/oeis-a162657.R1.lean#L157-L182 (via LTS Wiki)
-- Credit: @notswizz for den_of, sum_split and not_dvd_S.
theorem den_of (m n A : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : (∑ d ∈ m.divisors, d) * n = A * m) (hc : Nat.Coprime A n) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = n := by
  have e : (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) = ((A:ℤ):ℚ) / ((n:ℤ):ℚ) := by
    have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have h' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * n = A * m := by exact_mod_cast h
    push_cast
    rw [div_eq_div_iff hm' hn']
    push_cast at h'
    linarith
  rw [e]
  have := Rat.den_div_eq_of_coprime (a := (A:ℤ)) (b := (n:ℤ)) (by exact_mod_cast hn)
    (by simpa using hc)
  exact_mod_cast this

theorem sum_split (p k : ℕ) :
    ∑ i ∈ Finset.range (k+1), p^i = 1 + p * ∑ i ∈ Finset.range k, p^i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm, add_comm]

theorem not_dvd_S (p k : ℕ) (hp : p.Prime) : ¬ p ∣ ∑ i ∈ Finset.range (k+1), p^i := by
  rw [sum_split]
  intro h
  have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end A162657

/-!
# Canceling auxiliary factors in A162657

A multiplier Z supplied by the divisor sum of q^b can be used uniformly
for all exponents a, b where p divides that sum. The construction can
also draw factors from the adjusted p-part, subject to the same check.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
The starting valuation test was also described in @Value-DD's note #447619.
-/

namespace A162657
open Finset ArithmeticFunction

theorem geom_block (q x y : ℕ) :
    ∑ i ∈ range (x+y), q^i =
      (∑ i ∈ range x, q^i) + q^x * ∑ i ∈ range y, q^i := by
  rw [sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem geom_multiple {q x y : ℕ} (h : x ∣ y) :
    (∑ i ∈ range x, q^i) ∣ ∑ i ∈ range y, q^i := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,geom_block]
    exact dvd_add ih (dvd_mul_left _ _)

theorem period_divisor {p q d n : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hpp : p ∣ (q^d-1)/(q-1))
    (hsmall : ∀ j : Fin d, j.val ≠ 0 → ¬p ∣ (q^j.val-1)/(q-1))
    (hn : p ∣ ∑ i ∈ range n, q^i) : d ∣ n := by
  have hdv : p ∣ ∑ i ∈ range d, q^i := by rw [Nat.geomSum_eq hq.two_le]; exact hpp
  have hv := hdv.trans (geom_multiple (dvd_mul_right d (n/d)))
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  apply hsmall ⟨n%d,Nat.mod_lt _ hd⟩ he
  change p ∣ (q^(n%d)-1)/(q-1)
  rw [← Nat.geomSum_eq hq.two_le]
  have hsum : p ∣ ∑ i ∈ range (n%d+d*(n/d)), q^i := by rw [Nat.mod_add_div]; exact hn
  rw [geom_block] at hsum
  exact (Nat.dvd_add_left (hv.mul_left _)).mp hsum

/-- The numerator may pay for Z from either prime or from the other factors of Z. -/
theorem pay_aux {p q a b t Z u : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (he : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^t*u)
    (hu : Nat.Coprime (p*q) u)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1), p^i)
    (paid : Z ∣ (∑ i ∈ range (a+t+1), p^i) * u) : Realized (p^a*q^b) := by
  let m := p^(a+t)*q^b*Z
  have hc := Nat.coprime_mul_iff_left.mp cz
  have cp := Nat.coprime_pow_primes (a+t) b hp hq hne
  have cr := (hc.1.pow_left (a+t)).mul_left (hc.2.pow_left b)
  have cs := (hp.coprime_iff_not_dvd.mpr (not_dvd_S p (a+t) hp)).mul_left
    (hq.coprime_iff_not_dvd.mpr hnew)
  have unit := cs.mul_right hu
  obtain ⟨z,hz'⟩ := paid
  rw [hz'] at unit
  have hz1 := Nat.coprime_mul_iff_left.mp (unit.of_dvd_right (dvd_mul_left z Z))
  have hm := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos (a+t)) (pow_pos hq.pos b)) hz
  refine ⟨m,hm,den_of m _ z hm (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) ?_
    ((hz1.1.pow_left a).mul_left (hz1.2.pow_left b)).symm⟩
  unfold m
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime cr,
    isMultiplicative_sigma.map_mul_of_coprime cp, sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hq, mul_assoc _ _ (sigma 1 Z), he]
  calc
    _ = ((∑ i ∈ range (a+t+1),p^i)*u) * (p^(a+t)*q^b) := by rw [pow_add]; ring
    _ = _ := by rw [hz']; ring

/-- Increasing the p-exponent by s breaks the unwanted q-divisibility. -/
theorem break_cross {p q x s : ℕ} (h : q ∣ ∑ i ∈ range (x+1), p^i)
    (hs : ¬ q ∣ (∑ i ∈ range s, p^i)) :
    ¬ q ∣ ∑ i ∈ range (x+s+1), p^i := by
  rw [show x+s+1 = s+(x+1) by omega, geom_block, Nat.dvd_add_left (h.mul_left _)]
  exact hs

theorem compensate {p q a b t v : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : Nat.Coprime (p*q) v) (he : (∑ i ∈ range (b+1),q^i) = p^t*v)
    (hnew : ¬ q ∣ ∑ i ∈ range (a+t+1),p^i) : Realized (p^a*q^b) := by
  apply pay_aux (Z:=1) (t:=t) hp hq hne (by decide) (Nat.coprime_one_right _) _ hv hnew
    (one_dvd _)
  rw [isMultiplicative_sigma.map_one, mul_one, he]

theorem rescue {p q a b Z s w : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hz : 0 < Z) (cz : Nat.Coprime (p*q) Z)
    (weight : sigma 1 Z = p^s*w) (cw : Nat.Coprime (p*q) w)
    (hs : ¬ q ∣ ∑ i ∈ range s,p^i)
    (paid : Z ∣ (∑ i ∈ range (b+1),q^i) * sigma 1 Z) :
    Realized (p^a*q^b) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1),q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  by_cases h : q ∣ ∑ i ∈ range (a+t+1),p^i
  · have he' : (∑ i ∈ range (b+1), q^i) * sigma 1 Z = p^(t+s)*(v*w) := by
      rw [he,weight,pow_add]; ring
    rw [he'] at paid
    have hh := ((Nat.coprime_mul_iff_left.mp cz).1.symm.pow_right (t+s)).dvd_of_dvd_mul_left paid
    exact pay_aux (t:=t+s) hp hq hne hz cz he' (cv.mul_right cw)
      (by rw [← add_assoc a t s]; exact break_cross h hs) (hh.mul_left _)
  exact compensate hp hq hne cv he h

end A162657

namespace A162657.Quads.Pratt

def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | k+1, e =>
    if e = 0 then 1 % p else
    let r := modPow p a k (e/2)
    (a^(e%2)*(r*r)) % p

theorem modPow_eq (p a k e : ℕ) : modPow p a k e = a^e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [modPow]
    split_ifs with he
    · simp [he]
    dsimp only
    rw [ih]
    have h := (Nat.ModEq.refl (n:=p) (a^(e%2))).mul
      ((Nat.mod_modEq (a^(e/2)) p).mul (Nat.mod_modEq (a^(e/2)) p))
    rw [← pow_add,← pow_add,show e%2+(e/2+e/2) = e by omega] at h
    exact h

theorem cast_iff (p a e : ℕ) (hp : 1 < p) :
    (a : ZMod p)^e = 1 ↔ modPow p a 224 e = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff,modPow_eq]
  change a^e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

theorem member {q : ℕ} (hq : q.Prime) (v : List ℕ) (hv : ∀ x ∈ v, Nat.Prime x)
    (hd : q ∣ v.prod) : q ∈ v := by
  induction v with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hv _ List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => hv y (List.mem_cons_of_mem x hy)) h))

end A162657.Quads.Pratt

/-!
# Checking a large table of primes in short runs

A Lucas certificate refers to factors of p-1 by their indices in
the table. These indices must be smaller than the current one.
Each run extends the proved prefix. There is no primality oracle.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.CheckedPrimes
open Quads.Pratt

structure Test where
  w : ℕ
  refs : List ℕ

def Test.Valid (a : ℕ → ℕ) (i : ℕ) (e : Test) : Prop :=
  1 < a i ∧ a i - 1 ∣ (e.refs.map a).prod ^ 384 ∧
  modPow (a i) e.w 384 (a i - 1) = 1 ∧
  ∀ j ∈ e.refs, j < i ∧ modPow (a i) e.w 384 ((a i - 1) / a j) ≠ 1

instance (a : ℕ → ℕ) (i : ℕ) (e : Test) : Decidable (e.Valid a i) := by
  unfold Test.Valid; infer_instance

def Prefix (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, (a i).Prime

theorem lift_one {a : ℕ → ℕ} {i : ℕ} {e : Test}
    (prev : Prefix a i) (h : e.Valid a i) : Prefix a (i+1) := by
  intro j hj
  by_cases eq : j = i
  swap
  · exact prev j (by omega)
  subst j
  obtain ⟨hp,hd,hw,hv⟩ := h
  have cast (n : ℕ) : (e.w : ZMod (a i))^n = 1 ↔ modPow (a i) e.w 384 n = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod (a i)),ZMod.natCast_eq_natCast_iff,modPow_eq]
    change e.w^n % a i = 1 % a i ↔ _
    rw [Nat.mod_eq_of_lt hp]
  apply lucas_primality (a i) e.w ((cast _).mpr hw)
  intro r hr dr he
  have pr : ∀ p ∈ e.refs.map a, Nat.Prime p := by
    intro p h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact prev t (hv _ ht).1
  have hm := member hr _ pr (hr.dvd_of_dvd_pow (dr.trans hd))
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  exact (hv t ht).2 ((cast _).mp he)

def run (a : ℕ → ℕ) : ℕ → List Test → Bool
  | _, [] => true
  | i, e::es => decide (e.Valid a i) && run a (i+1) es

theorem extend_run {a : ℕ → ℕ} {k : ℕ} (prev : Prefix a k)
    (v : List Test) (ok : run a k v = true) : Prefix a (k+v.length) := by
  induction v generalizing k with
  | nil => exact prev
  | cons e v ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,show k+(v.length+1) = k+1+v.length by omega]
    exact ih (lift_one prev ok.1) ok.2

end A162657.CheckedPrimes

namespace A162657
open Finset ArithmeticFunction

theorem geom_congr_one {r N : ℕ} (hr : r ≡ 1 [MOD N]) (k : ℕ) :
    (∑ i ∈ range k, r^i) ≡ k [MOD N] := by
  have e : (∑ i ∈ range k, r^i) ≡ (∑ i ∈ range k, (1:ℕ)^i) [MOD N] :=
    Nat.ModEq.sum (fun i _ => hr.pow i)
  simpa using e

theorem geom_product (x a b : ℕ) :
    ∑ i ∈ range (a*b), x^i = (∑ i ∈ range b, (x^a)^i) * ∑ i ∈ range a, x^i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, geom_block, ih, sum_range_succ, add_mul, pow_mul]

end A162657

/-!
# Simultaneous shifts at two target primes

The trial exponents are a+s+t and b+1. An auxiliary integer Z is
paid for by the two geometric sums. The variable t is the full
11-adic valuation of the sum at q. The integer s is fixed by Z.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven
open Finset ArithmeticFunction Quads.Pratt

/-- A modular test for divisibility by a factor of a very long sum. -/
def hit (r W q k : ℕ) : Prop :=
  modPow ((q-1)*r) q 96 k * W ≡ W [MOD (q-1)*r]

instance (r W q k : ℕ) : Decidable (hit r W q k) := by unfold hit; infer_instance

theorem hit_iff {r W q k : ℕ} (hq : q.Prime) :
    hit r W q k ↔ r ∣ (∑ i ∈ range k,q^i)*W := by
  have h : q^k*W = W + (q-1)*((∑ i ∈ range k,q^i)*W) := by
    rw [← mul_assoc,mul_comm (q-1),geom_sum_mul_of_one_le hq.pos,← one_add_mul,
      Nat.add_sub_of_le (Nat.one_le_pow _ _ hq.pos)]
  have e := (Nat.mod_modEq (q^k) ((q-1)*r)).mul_right W
  rw [h] at e
  unfold hit
  rw [modPow_eq]
  constructor
  · intro d
    have hh := e.symm.trans d
    rw [← Nat.modEq_zero_iff_dvd]
    apply Nat.ModEq.mul_left_cancel' (Nat.sub_ne_zero_of_lt hq.one_lt)
    rw [mul_zero]
    exact Nat.ModEq.add_left_cancel' W (by rw [add_zero]; exact hh)
  · intro d
    have hh := (Nat.modEq_zero_iff_dvd.mpr d).mul_left' (q-1)
    apply e.trans
    simpa only [mul_zero,add_zero] using hh.add_left W

/-- The quotient of the long sum by its first block is a q-unit. -/
theorem extra_unit {p q a g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hg : g ∣ a+1) (ok : (¬q ∣ ∑ i ∈ range (a+1),p^i) ∨
      (q ∣ (∑ i ∈ range g,p^i) ∧ ¬q ∣ a+1)) :
    ∃ V, (∑ i ∈ range (a+1),p^i) = V*(∑ i ∈ range g,p^i) ∧ Nat.Coprime (p*q) V := by
  obtain ⟨k,hk⟩ := hg
  let V := ∑ i ∈ range k,(p^g)^i
  have eq : (∑ i ∈ range (a+1),p^i) = V*(∑ i ∈ range g,p^i) := by
    rw [hk,geom_product]
  have dv : V ∣ (∑ i ∈ range (a+1),p^i) := by rw [eq]; exact dvd_mul_right _ _
  refine ⟨V,eq,((hp.coprime_iff_not_dvd.mpr (not_dvd_S p a hp)).of_dvd_right dv).mul_left
    (hq.coprime_iff_not_dvd.mpr ?_)⟩
  intro h
  rcases ok with hu|⟨hs,hn⟩
  · exact hu (h.trans dv)
  have hc : p^g ≡ 1 [MOD q] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos),← geom_sum_mul_of_one_le hp.pos]
    exact hs.mul_right _
  have di := ((geom_congr_one hc k).dvd_iff (dvd_refl q)).mp h
  rw [hk] at hn
  exact hn (di.mul_left g)

/-- The b+2 sum has t copies of 11 and no factor q. -/
def AtLevel (q y t : ℕ) : Prop :=
  ∃ u, (∑ i ∈ range y,q^i) = 11^t*u ∧ Nat.Coprime (11*q) u

theorem exists_level {q : ℕ} (b : ℕ) (hq : q.Prime) : ∃ t, AtLevel q (b+2) t := by
  have hq₀ := not_dvd_S q (b+1) hq
  have hn : (∑ i ∈ range (b+2),q^i) ≠ 0 := fun h => hq₀ (h ▸ dvd_zero _)
  obtain ⟨t,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 11 (by decide)
  rw [he] at hq₀
  exact ⟨t,u,he,((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr hu).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq₀).of_dvd_right (dvd_mul_left u _))⟩

/-- The 11-adic valuation at the start of a block. -/
def Count (q k t : ℕ) : Prop :=
  hit (11^t) 1 q k ∧ ¬hit (11^(t+1)) 1 q k

instance (q k t : ℕ) : Decidable (Count q k t) := by unfold Count; infer_instance

theorem level_of_count {q k b t : ℕ} (hq : q.Prime) (cnt : Count q k t)
    (hd : k ∣ b+2) (unit : ¬11 ∣ ∑ i ∈ range ((b+2)/k),(q^k)^i) :
    AtLevel q (b+2) t := by
  have hp : Nat.Prime 11 := by decide
  unfold Count at cnt
  rw [hit_iff hq,hit_iff hq,mul_one] at cnt
  obtain ⟨⟨w,hw⟩,hn⟩ := cnt
  have cn : Nat.Coprime 11 w := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rw [hw,pow_succ] at hn
    exact hn (mul_dvd_mul (dvd_refl _) h))
  let V := ∑ i ∈ range ((b+2)/k),(q^k)^i
  have eq : (∑ i ∈ range (b+2),q^i) = 11^t*(V*w) := by
    calc
      _ = V*(∑ i ∈ range k,q^i) := by
        unfold V
        rw [← geom_product,Nat.mul_div_cancel' hd]
      _ = _ := by rw [hw]; ring
  refine ⟨V*w,eq,((hp.coprime_iff_not_dvd.mpr unit).mul_right cn).mul_left ?_⟩
  apply (hq.coprime_iff_not_dvd.mpr (not_dvd_S q (b+1) hq)).of_dvd_right
  change V*w ∣ ∑ i ∈ range (b+2),q^i
  rw [eq]
  exact dvd_mul_left _ _

theorem level_of_end {q k b t : ℕ} (hq : q.Prime) (cnt : Count q k t)
    (ht : 0 < t) (hd : k ∣ b+2) (last : ¬ k*11 ∣ b+2) :
    AtLevel q (b+2) t := by
  apply level_of_count hq cnt hd
  have h := (hit_iff hq).mp cnt.1
  rw [mul_one] at h
  have hc : q^k ≡ 1 [MOD 11] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos),← geom_sum_mul_of_one_le hq.pos]
    exact ((dvd_pow_self _ ht.ne').trans h).mul_right _
  intro hh
  have dvd := ((geom_congr_one hc ((b+2)/k)).dvd_iff (dvd_refl 11)).mp hh
  exact last ((mul_dvd_mul (dvd_refl k) dvd).trans (dvd_of_eq (Nat.mul_div_cancel' hd)))

theorem no_early {r p k : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (div : p ∣ (r^k-1)/(r-1))
    (first : ∀ i : Fin k, i.val ≠ 0 → ¬p ∣ (r^i.val-1)/(r-1))
    (n : ℕ) (hn : ¬k ∣ n) : ¬p ∣ ∑ i ∈ range n,r^i := by
  intro hs
  have hd : n%k ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  apply first ⟨n%k,Nat.mod_lt _ hk⟩ hd
  change p ∣ (r^(n%k)-1)/(r-1)
  rw [← Nat.geomSum_eq hr]
  rw [← Nat.geomSum_eq hr] at div
  have hx := div.trans (geom_multiple (dvd_mul_right k (n/k)))
  have whole : p ∣ ∑ i ∈ range (n%k+k*(n/k)),r^i := by rw [Nat.mod_add_div]; exact hs
  rw [geom_block] at whole
  exact (Nat.dvd_add_left (hx.mul_left _)).mp whole

/-- A certified multiplier contributes one q and s copies of 11.
It is usable for every length divisible by k on the q side. -/
def Offer (q k g s : ℕ) : Prop :=
  ∃ Z w : ℕ, 0 < Z ∧ Nat.Coprime (11*q) Z ∧
    (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z = 11^s*q*w ∧
    Nat.Coprime (11*q) w ∧
    Z ∣ (∑ i ∈ range k,q^i)*((∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z)

theorem use_offer {q k g s a b t : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (offer : Offer q k g s) (atY : AtLevel q (b+2) t) (hk : k ∣ b+2)
    (hg : g ∣ a+(s+t)+1)
    (ok : (¬q ∣ ∑ i ∈ range (a+(s+t)+1),(11:ℕ)^i) ∨
      (q ∣ (∑ i ∈ range g,(11:ℕ)^i) ∧ ¬q ∣ a+(s+t)+1)) :
    Realized (11^a*q^b) := by
  have hp : Nat.Prime 11 := by decide
  obtain ⟨Z,w,hz,cz,hw,cw,paid⟩ := offer
  obtain ⟨u,hu,cu⟩ := atY
  obtain ⟨V,hV,cV⟩ := extra_unit hp hq hg ok
  let X := a+(s+t)
  let m := 11^X*q^(b+1)*Z
  have hm : 0 < m := mul_pos (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hz
  obtain ⟨cp,cq⟩ := Nat.coprime_mul_iff_left.mp cz
  have cc := (cp.pow_left X).mul_left (cq.pow_left (b+1))
  have eq : sigma 1 m = (11^(s+t)*q)*(V*u*w) := by
    unfold m X
    rw [isMultiplicative_sigma.map_mul_of_coprime cc,
      isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_pow_primes _ _ hp hq hne),
      sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq,hV,hu,pow_add]
    calc
      _ = V*(11^t*u)*((∑ i ∈ range g,(11:ℕ)^i)*sigma 1 Z) := by ring
      _ = _ := by rw [hw]; ring
  have hd : Z ∣ sigma 1 m := by
    have d := paid.trans (mul_dvd_mul (geom_multiple hk) (dvd_refl _))
    rw [eq]
    rw [hu,hw] at d
    exact (d.mul_left V).trans (dvd_of_eq (by rw [pow_add]; ring))
  rw [eq] at hd
  obtain ⟨r,er⟩ := ((cp.symm.pow_right (s+t)).mul_right cq.symm).dvd_of_dvd_mul_left hd
  have cr := ((cV.mul_right cu).mul_right cw).of_dvd_right (show r ∣ V*u*w by
    rw [er]; exact dvd_mul_left _ _)
  obtain ⟨c1,c2⟩ := Nat.coprime_mul_iff_left.mp cr
  refine ⟨m,hm,den_of m _ r hm (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) ?_
    ((c1.pow_left a).mul_left (c2.pow_left b)).symm⟩
  rw [← sigma_one_apply,eq,er]
  unfold m X
  rw [pow_add 11 a,pow_succ q b]
  ring

/-- Two shifts that are incongruent modulo the order cannot both fail. -/
theorem use_either {q k s d a b : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (lo : Offer q k 1 s) (hi : Offer q k 1 (s+d))
    (sep : ¬q ∣ ∑ i ∈ range d,(11:ℕ)^i) (hk : k ∣ b+2) :
    Realized (11^a*q^b) := by
  obtain ⟨t,ht⟩ := exists_level b hq
  by_cases cl : q ∣ ∑ i ∈ range (a+(s+t)+1),(11:ℕ)^i
  · apply use_offer hq hne hi ht hk (one_dvd _)
    left
    rw [show a+(s+d+t)+1 = (a+(s+t))+d+1 by omega]
    exact break_cross cl sep
  exact use_offer hq hne lo ht hk (one_dvd _) (.inl cl)

end A162657.Eleven

/-!
# A necessary condition for a counterexample with two prime factors

Any failure gives one integer X at which all applicable multipliers
have the same exceptional prime. The exponent of q is unrestricted.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
This formalizes the multiplier principle of @renatocastro33 in
Left to Solve notes #1449999 and #1451541 on A162657.
-/

namespace A162657.Pair
open Finset ArithmeticFunction

/-- E contains all primes at which the indicated shift might fail. -/
def Shift (p g s E : ℕ) : Prop :=
  ∃ Z W : ℕ, 0 < Z ∧ Nat.Coprime p Z ∧ sigma 1 Z = p^s*W ∧ Nat.Coprime p W ∧
    Z ∣ (∑ i ∈ range g,p^i)*sigma 1 Z ∧ Z*W*(∑ i ∈ range s,p^i) ∣ E

def Blocked (p q X : ℕ) : Prop :=
  ∀ {g s E : ℕ}, Shift p g s E → g ∣ X+s → q ∣ E

theorem obstruction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (bad : ¬Realized (p^a*q^b)) :
    ∃ t : ℕ, q ∣ (∑ i ∈ range (a+t+1),p^i) ∧ Blocked p q (a+t+1) ∧
      (0 < t → p ∣ ∑ i ∈ range (b+1),q^i) := by
  have hq0 := not_dvd_S q b hq
  have hn : (∑ i ∈ range (b+1), q^i) ≠ 0 := fun h => hq0 (h ▸ dvd_zero _)
  obtain ⟨t,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  rw [he] at hq0
  have cv := (hp.coprime_iff_not_dvd.mpr hv).mul_left
    ((hq.coprime_iff_not_dvd.mpr hq0).of_dvd_right (dvd_mul_left v (p^t)))
  have h : q ∣ (∑ i ∈ range (a+t+1),p^i) :=
    of_not_not (fun hh => bad (compensate hp hq hne cv he hh))
  refine ⟨t,h,?_,?_⟩
  · intro g s E rule hd
    obtain ⟨Z,W,hz,cpz,wt,cpw,paid,fac⟩ := rule
    by_contra ne
    have c := (hq.coprime_iff_not_dvd.mpr ne).of_dvd_right fac
    obtain ⟨czw,cs⟩ := Nat.coprime_mul_iff_right.mp c
    obtain ⟨cz,cw⟩ := Nat.coprime_mul_iff_right.mp czw
    have haux : Z ∣ (∑ i ∈ range (a+t+s+1),p^i)*sigma 1 Z := by
      have d : g ∣ a+t+s+1 := by rwa [add_right_comm (a+t) s 1]
      exact paid.trans (mul_dvd_mul (geom_multiple d) (dvd_refl _))
    rw [wt,mul_left_comm] at haux
    have hpay := (cpz.symm.pow_right s).dvd_of_dvd_mul_left haux
    apply bad
    refine pay_aux (Z:=Z) (t:=t+s) (u:=v*W) hp hq hne hz (cpz.mul_left cz)
      ?_ (cv.mul_right (cpw.mul_left cw)) ?_ ?_
    · rw [he,wt,pow_add]; ac_rfl
    · rw [← add_assoc a t s]
      exact break_cross h (hq.coprime_iff_not_dvd.mp cs)
    · rw [← add_assoc a t s,← mul_assoc,mul_right_comm]
      exact hpay.mul_right _
  · intro ht
    rw [he]
    exact (dvd_pow_self _ ht.ne').mul_right _

end A162657.Pair

/-!
# A table of auxiliary primes verified by Lucas tests

The search tree stores blocks of 24 integers. Each proof below certifies
a new interval of indices using only the already verified prefix.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.JointPrimes
open A162657.CheckedPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 93 then
    if j < 46 then
      if j < 23 then
        if j < 11 then
          if j < 5 then
            if j < 2 then
              if j < 1 then
                (7,0xb34e7c98f0debb6abd5a94a7ce97264468b0e14182)
              else
                (8,0xdfd3c7c5c1bfb5b3ada7a39d97958b89837f716d6b676561)
            else
              if j < 3 then
                (9,0xb3d86bb5ba8d2e7b399bcce4b1b8cc561f0d83c05f6f177ba5cae3)
              else
                if j < 4 then
                  (9,0xfbfcfd7e7eff4f9fcde4f0777b7d8ebf4ba3cce471b85bfdeeeb6f)
                else
                  (10,0xa4e8da1e83a06779ae699965f966579464b9063b8e6338b6238760b825fd)
          else
            if j < 8 then
              if j < 6 then
                (10,0xcef37cd72bca71dc4f05c06f9bd6efb9ee3b76d7b3ec5af6b3aaea5a8695)
              else
                if j < 7 then
                  (10,0xf97dff5fd1f2fc7ee7b3eb7a9e8797e3f8bddf73dc76dd7f5bd6755d1f3d)
                else
                  (11,0x9172063fc698c71762ac4f89311621c3f85b09e12c1b83303e04c077fafedfabf1)
            else
              if j < 9 then
                (11,0xa5349e8dd17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4ec93)
              else
                if j < 10 then
                  (11,0xbe779eeddd5ba373ee5dc9b7f6ced6dabb4f67eccd95b2763ec0d77acb576abd2f)
                else
                  (11,0xd43a7742e83cff9e732e5bcab94f26e49c8f9071ee2fc5788f0fe17c2383703dfb)
        else
          if j < 17 then
            if j < 14 then
              if j < 12 then
                (11,0xec3d5faaf51e9fd2fa2f27e3fc4f84efddf7bdf78edfdb3b4f66ec5d77ae756ea3)
              else
                if j < 13 then
                  (12,0x82982782382181580f8057ed7eb7e17db7d37cf7cd7c97bb7b579f79d78d78b77977376d)
                else
                  (12,0x8f58ef8e98e18dd8db8cb8c38bf8bd8ad89f89b88387186985f85d85985385184183f833)
            else
              if j < 15 then
                (12,0x9a999b98f98998597797196b95f95995594f94d94994393592f92b92592391d9079058f9)
              else
                if j < 16 then
                  (12,0xa85a81a7fa7ba6fa67a63a61a57a49a3da39a31a21a1fa139fd9f79f59ef9eb9e39d99ad)
                else
                  (12,0xb47b3fb2db29b23b1bb03af3af1aedae7ae5ad9acfac1abdab5aabaa9a9fa99a97a93a8b)
          else
            if j < 20 then
              if j < 18 then
                (12,0xc31c2fc25c11c0bbfbbe9bddbcfbcbbc3bb9bb7b9bb99b93b8db89b7bb6fb65b5db57b51)
              else
                if j < 19 then
                  (12,0xd3dd2dd1fd13d0fd03d01cfbcf7cebce5ce3cc7cb9cb5cb3c9dc95c91c83c77c6dc61c5b)
                else
                  (12,0xe1de17e09dffdfddf3de7dd5dd3dcddc9dbddb7dabda3d8dd8bd87d85d81d79d69d55d3f)
            else
              if j < 21 then
                (12,0xf0bf07ef9eefeeded5ed1ec3eb7eb1e9be95e87e7de71e6be5de59e57e4be3be35e2fe27)
              else
                if j < 22 then
                  (12,0xfd9fd3fd1fbbfb5fb3fadfa7fa3fa1f7ff6bf67f5bf59f4ff4df47f43f31f29f25f17f0d)
                else
                  (13,0x873c3261830bb858c2be14709d849c21e10b07b83cc1ce0d305181fc09604301f807c00dffafe9)
      else
        if j < 34 then
          if j < 28 then
            if j < 25 then
              if j < 24 then
                (13,0x90ec8363f71f58f7c79e3a31c58e1c69e34b18d8c0c5be2d31638afc51627312d88ac42e1fb0f1)
              else
                (13,0x9b6cda66cf3579a1ccb663330d983cb7e5a32cd960cafe5672af94bc9f64e725f929c91e48322b)
            else
              if j < 26 then
                (13,0xa6ad2de9634a1a46d1be89b445a1dd0ce85f4219fccfce7db3eb9efcf667773af9cece2e70f37b)
              else
                if j < 27 then
                  (13,0xb12d86ec2b60fb03d7deb9b5c5addd6d6b0757dab5d59eacb55faa4d506a6f52ba94d47ea0b4e7)
                else
                  (13,0xbc6dddeec7741b93dc3ee136edb6ddb66da76cfb61daf6d6b6afb4fda4eceb66db34d93ec73633)
          else
            if j < 31 then
              if j < 29 then
                (13,0xc72e3071678adc53e27711f885c3fe1f708783bc0ee04f00f7ffbfadfcef977c9bdfde96f37795)
              else
                if j < 30 then
                  (13,0xd53ea4f4fba7bd34e93747fa35d17e8b7447a17d01e7f73b79b5cd1e66732f981cbce5271fb8f5)
                else
                  (13,0xe04efdf7dfbd7ddfee9f73bb91dc1edff6cbb59daaed1f677b31d7febef5e7ae3d64eae7563aad)
            else
              if j < 32 then
                (13,0xed9f697b13d7debdf5a7ac7d35e91f487a37d09e70f32796bca5e4cf237903c73e27f0b7857c19)
              else
                if j < 33 then
                  (13,0xfb3fd2fe93f1bf80fbf7dbbecbf63fa57d1fe89f38f9b7c9be2ff15f85fc27e07efaf787bb7dc5)
                else
                  (14,0x83b60e3830e0b1822607d814604d807601b8045fff7f85fd37eedfb57ebdfa57e75f997e5df917e15f75)
        else
          if j < 40 then
            if j < 37 then
              if j < 35 then
                (14,0x8a1e27f898e221883e209880e1f5875e1c787061b5865e18585f6173857e14f8526141844e10d83fe0fb)
              else
                if j < 36 then
                  (14,0x902e4058fbe3e38f563c98efe3a78e5638f8e0e3638d1632f8ca63278c2e3098c0e2f78bb62e18af62a3)
                else
                  (14,0x982e5f997665cf96c659f964e58d9606519944e50193de4f5937e4dd935e4cb92d64a191e644190f6419)
            else
              if j < 38 then
                (14,0xa1d6861a14683fa0f681fa00e7ef9f8e7c19e767779cd66dd9b566c39ab669b9a3e6839a0667b98d660f)
              else
                if j < 39 then
                  (14,0xadb6b55ad3eaf1aae6a5fa956a4fa896a01a7b69bfa68698fa60e975a59695da4168d5a3068bda2ee897)
                else
                  (14,0xb896e1fb866e07b77edc5b6d6db3b5c6d1fb386cdbb32ecb7b24ec69b0d6c2fb05ec0fb026bf3afaeb6f)
          else
            if j < 43 then
              if j < 41 then
                (14,0xc9ef215c8271f7c70f1b1c6a7145c4e712dc3f7079c16efdbbd5ef51bd16f0bbb9eec3badeea3ba76e97)
              else
                if j < 42 then
                  (14,0xd8175e7d70f5a1d66f581d5ef565d4274d3d247481d1b7469d15f445d06f401cf4f3adcdaf2f3cb2729f)
                else
                  (14,0xe68791de4078c5e23f847e1077c9ddff75ddd3f749dd17707dc076f7db8f6cddaef6afdab7659d93f623)
            else
              if j < 44 then
                (14,0xf4b7d1bf437cf7f3c7cd1f227c85f0d7c29ef0fbb7ee97b53ed17b39eb87acde96fa2be84f9ebe7979bb)
              else
                if j < 45 then
                  (15,0x826b048608ac0b7814701b6030c03f8042fff5ff8bfd37ecafbbdf6dbec37c52f825f02bdb57b3af65debdbd73)
                else
                  (15,0x8b4715fe295c4ad88b31146214c3c7875f0ea61c9c38d864b0b8e165c2c584e7094e111c219835705de09fc13b)
    else
      if j < 69 then
        if j < 57 then
          if j < 51 then
            if j < 48 then
              if j < 47 then
                (15,0x940725ce4b4c945927b2466486c8e5917321ae42dc8599063201e3fdc74b8e731cd6397c7298da71a762fbc5af)
              else
                (15,0x9baf373e6d8cd819acb3566679cc9398ab312e60acc0197e32fa65efcbbb97672e16577caed95632a3e53eca23)
            else
              if j < 49 then
                (15,0xa1df43b6871d0a1a0e340fe80ecfcf9f773ea67c2cf3f9e4b3b0675ace959d233a1673cce5f9c6b386670bcde1)
              else
                if j < 50 then
                  (15,0xa9535276a35d449a8274ffe9fad3f3a73f4e06975d2e5a5774ac694ed281a437484e8f1d1c1a34f45e68a4d135)
                else
                  (15,0xb4ff699ecccd94db0bb603ebf2d75fae3f5b56b58d69baceb592eb1cd615abe7579eadbd585aac75546a7bd4e9)
          else
            if j < 54 then
              if j < 52 then
                (15,0xbceb795ef16de0dbb2b75e6eb6dd5bba2773b6e5fdc7db8eb7136e25dc0bb7936ec6dc3db2bb6336c3ed5dda95)
              else
                if j < 53 then
                  (15,0xc91b9177215e409c5ab8a37129e251c43b87c70f0e1cdc323844f07ae0cdc15b81e6ffddf77be777c46f5bde8b)
                else
                  (15,0xd50fa8af4b5e94fd28fa40747fe8d1d17ba27f426e83fce639c0f35ae63bcc0f97ef2f1e5b9cb4393e7260e4ab)
            else
              if j < 55 then
                (15,0xdfebbfc77ceef7ddef3bc7f75fee77dc77b80f6cced93daf7b5876aeed0fd9d7b25f5c9eb59d64fac17564ea93)
              else
                if j < 56 then
                  (15,0xebd7d65fac5f4a7e91bd1af9d5f393e6afcc3797ef2a3e52bc9c790bf211e40fc7ef8e5f195e30fc1e7827f039)
                else
                  (15,0xf9b7f127df5fb8bf677ebe7d4ff9fff3b3e727cd8f993f1f7e367c5ff879f0c3dee7bd3f771eebfdd2fb96f685)
        else
          if j < 63 then
            if j < 60 then
              if j < 58 then
                (16,0x840583ed83e983cb832182cf82bd826f824f824381bb80c9803f80157fed7eb97e9d7e9b7e477e017dad7d637d597d4d)
              else
                if j < 59 then
                  (16,0x8c178c0b8bf78b078ad78a1989ef8963891b8843883d88218777875b871d86cf869985e185db85cd85a58587854b8447)
                else
                  (16,0x955f953595099373931f92c392bf92ad92a19085900d8fe18fc98f698eab8e518e258e018d0d8d018cdd8cc58c998c47)
            else
              if j < 61 then
                (16,0x9faf9f539e959d979cf19cd99cd79cbb9caf9ba79b9f9a7f997d993b98f99793975d9751971596fd96fb96d3963d9635)
              else
                if j < 62 then
                  (16,0xa7d7a7b1a7aba795a793a6f7a6dfa651a63da60da5e3a561a39fa32ba301a2c5a291a229a1eda1b7a141a057a03fa039)
                else
                  (16,0xb413b3e1b281b1f5b1e5b107afcfaf99ae4fae4dada1ad53ad05acebabc5aaefaaabaa83aa81aa47aa17a9eba943a87d)
          else
            if j < 66 then
              if j < 64 then
                (16,0xbbb1baf1baafba79ba65ba29ba25b9efb9d1b93bb8afb70db69fb66fb657b639b633b61bb609b5bbb5a3b54bb495b417)
              else
                if j < 65 then
                  (16,0xc613c551c51dc4f7c4a5c487c461c455c41fc3e3c383c347c2b3c1ffc15bc12bc103c031bef9becfbeb5bd17bc33bc03)
                else
                  (16,0xd1b1d099d033d015cfb5cf4dcef5ce0bcd5bccd1cbb3cb87cb71cb17ca8dc9cbc919c8efc857c7cfc757c72dc6a9c623)
            else
              if j < 67 then
                (16,0xe0f3e09fe053e003ddbfdd7ddcc7dca9dc27db8fda1dda0bd94fd891d88fd823d7a7d5efd549d489d459d2e9d27fd1d5)
              else
                if j < 68 then
                  (16,0xf499f3c1f373f319f0f1f0d3eef1edf5ebfdebb7eb85eb09eadfea35e8e1e80fe6e3e68de48fe3ffe377e1f7e14fe135)
                else
                  (17,0x844ac222e0ceb053d820dc0f86074700b18052c00ae001f00017ff8bf165f76efb4d7d4cbe895f29ef8ff7c50bdbadecb6f521)
      else
        if j < 81 then
          if j < 75 then
            if j < 72 then
              if j < 70 then
                (17,0x8d2fc6626311b178b8b97c54e62a3314b98a05c4c7624ab11b388bcc438e20830f7b8760c39fe1a4709d584dbc237e116708af)
              else
                if j < 71 then
                  (17,0x9813cbe8e5f232dd59635cada652c3280b939fc9c564d1f25159267c921e48eb216d9087c76d639c71cbd8e59c700e37e31a73)
                else
                  (17,0xa1b4d09fe822340539ff6cfc667d1f3ddd9edfcecbe72f7381f9bf3cdc166c7f36279ab0cd3fe690734819a14ccf36632b30ff)
            else
              if j < 73 then
                (17,0xab78d5236a83f5203a8b1d429e9f2b4f45a721d334696b74ae9a560d2a5e936f47c7a382d1bd68bb345c9a2e3d1486884b43fb)
              else
                if j < 74 then
                  (17,0xb86ddbd86de6f6ef1b762db81ed86f6b9bb544da906d36368f1b2a0d849ebfaf5bdbadded6da6b6835aa5ad2ad6106b03b57d3)
                else
                  (17,0xc63fe2b1f14eb890dc461e229f0ba38307c057e026efdc37e8bbf1bdf526f9cf7addbcedde01eeec3758dba72dcc86e4eb715f)
          else
            if j < 78 then
              if j < 76 then
                (17,0xd548ea63f510ba7afd32fe992f4a7ba3b9d179e88f74263a0fbcf90e6b572e1f96f7cb07e4f8723ff9111c804e3ab71d1f8dcf)
              else
                if j < 77 then
                  (17,0xe2e8f12ff88efc27fe07eef54779d7ba13dcc7ee5cf71b7b65fdb27ececf653fb257d8e4ec487604bafe7d7f1eb9475b13ab8b)
                else
                  (17,0xf57efa557d21be763f38af9637c69fe2f5f111f8617c053def3ef0cf73cfb643da19eb85f5647aa73d1c1e6f9f34579867c843)
            else
              if j < 79 then
                (18,0x8170e02c1807a60177802cdffe17f52dfc877ee85fae97e28df7b77dbfdf6b57da75f51f7d2b5f4717cf3df2c17c84df03d7b0c5ebe9)
              else
                if j < 80 then
                  (18,0x8f53e3b938e71638378d9c6364d8d88e2cdf8a20e2865894ae1ecf8682617218556611bd8455e112b83c9e0d6b83346090b81f360753)
                else
                  (18,0x9ce2e737d9c1fe6e9d9a09665eb98aa661fd97ec65f459794e5a2f961de5723957ae543f94576508193ff64f659313e4b4792a1e3e43)
        else
          if j < 87 then
            if j < 84 then
              if j < 82 then
                (18,0xabe56af19ab6deaaabaa0fea7c3a66b69957a5d9e9651a516690d7a31868849a1b4e80fd9ffae7f599f3367a999e51e78d79d9ae740d)
              else
                if j < 83 then
                  (18,0xbcedeef3fbb9e6ed57bb216e9c9ba65ee7c3b6be6d8e9b4cf6d031b32fecc5db04d6bfd5afafebd93aee46bab9ae62eb931ae3c6b1a5)
                else
                  (18,0xca1172827c9cc7264bc8c9f20e9c7def1ab9c6a97190fc53a70e69c38270cfbc1fdf0709c0d07032bc0a2701edbead6f857bd6eef447)
            else
              if j < 85 then
                (18,0xdc7176e2ddb3076c91d97e760d7d78075797d5ab747cbd1cbf4223cfeb73f73cf86f3a7fcd55f32adcc3ef2f3bcbb372defcb66f2d0d)
              else
                if j < 86 then
                  (18,0xeadf7a915e9e9f9ae5e66bf98b3e61979365e470f8f89e34bf89a1e23b788b7e1967862fe02b77ee5df6077c7fde4af7637dd0877261)
                else
                  (18,0xfb5ffed79fa207e44df8e27e353f7fc7d7d1f55e7d4abf37f7cd0ff2ec7c869f1f67c2e1f05d7bf7defb87b9e7edba7b45bec3cfac25)
          else
            if j < 90 then
              if j < 88 then
                (19,0x84bdb086460f58c1d978392b070760df0c1231821f70433e0838c036f8058b008a60112c0201801ef002c5ff6bbfc797f74efdd0dfb42bef6f)
              else
                if j < 89 then
                  (19,0x900ff1fa5e3d29c76d18ea4b1d2d63888c6fb18dd131a876347dc63f38b37f156262946c4ea98915f11a6e2320c43e3884c30ee8e18eec2a3f)
                else
                  (19,0x9e4473bfee76c3ce9d19ab033533664dbcc3f997ae72f44e58f5cb1b1957ab296164d47c986792c332543649ecc92b3923ab246264897c844b)
            else
              if j < 91 then
                (19,0xabdef575beac47d5417aa0ff53066a59dd471fa67bb4c496979cd2ba3a46af45f7e89a4d1091a1f0742aee852dd07f5a02233face7947cf237)
              else
                if j < 92 then
                  (19,0xbe89f7a8bef3b7ddeddbb48b746eee5f8dc621b5abb69c4ed04bd9fa7b3bb364ffec9e2d8d71b1abf624c6c29dd8303af89b5cb46b82dd63b1)
                else
                  (19,0xd009b9fb973522e6437cc6539867f2f30e540bca2fb92307223ae354bc68678c8cf158de20ddc39bf853d70542e088fc07b37fb86fd23df7ef)
  else
    if j < 140 then
      if j < 116 then
        if j < 104 then
          if j < 98 then
            if j < 95 then
              if j < 94 then
                (19,0xe251bc47677b86ef041dd52bba4ef6fc9edb17db563b67876630ec88dd866bb0bb760c0ebba3d3b1ba73674935e8f95d1cbba2caf4295e8447)
              else
                (19,0xfb213f5f67e72afcc51f7cd3eab5fd3b0fa555f2f67e5d8fbf60f7b09ee4abdc5b7b678f6aadea6b7d0bc79da3f30c9e6117c92df8b44f15b5)
            else
              if j < 96 then
                (20,0x87745873ad8609f853af84bdb84b7b849d38404f83eb783e1383bed83a1182ae98267981f3581bb781919810af80e7380bb17f9157f74d7ed4b7dac5)
              else
                if j < 97 then
                  (20,0x90487900fd8f9d18f90b8f8798eaa58e6c78e2af8de358daf78da438d8898d6d18cd178cc458cc418c49b8c0358b68b8aebd8abb18a059897af885a1)
                else
                  (20,0x9b73b9b2e19b1fd9ac6999aa999193985e196d2195eb795db5949ff936fd930cd92edb92e0792a7f92a19925ff925b791d7191907916ff9163991507)
          else
            if j < 101 then
              if j < 99 then
                (20,0xabdedabb4da9b2fa9ad7a9805a9675a8ac7a67b9a4f2da463ba45b1a2943a245da1a5ba11a1a00df9fe539f66d9e2ed9da3b9d7e39cb599c7bd9c3d7)
              else
                if j < 100 then
                  (20,0xbf287bf1b9ba7f9ba377b875fb82f1b8189b764fb69f5b6713b55f1b4eb3b47e5b4461b2d7db25c7b1605b1389b0e5db09fbb091bb087fb0003ad94b)
                else
                  (20,0xcd60fccd0fcbcedcab47ca817ca09dc955fc8f4dc8779c83c3c7f39c6ae5c5aebc5231c4de3c4367c42adc3821c33ebc29e9c18d9c0983bfdc1bf89d)
            else
              if j < 102 then
                (20,0xe2519e1671e1641e0a67dfb8fdfa5ddd885dd083db62fd9e05d926dd91f9d832fd79a7d6613d5607d4e99d4281d3bbbd3819d3069d1c7bd040fcfdc9)
              else
                if j < 103 then
                  (20,0xf98a1f7da7f5d55f52f7f4ec1f3b17f2c05f21a3f1b1deff11ecca1ec4c5ec299ebea3eb9e1eaa31ea9c1e980de9711e89d5e696be569de46e3e28d9)
                else
                  (21,0x87c26c3ad061cbdf0d7f185d9dc22ade10543080a983ef5c1adb60d49705f4182a03c12475fea8afb5e17da78bec33df614efb05f7d7d8beac95f40b6f9e9b)
        else
          if j < 110 then
            if j < 107 then
              if j < 105 then
                (21,0x9d305ce32a670f5f387859b370cc51b65cb172ae4d951dbca55ae527fb2692392a18c87f6e405a31a4c98ca3cc6402e30e3b16d178aba5c4f24e26b0311905)
              else
                if j < 106 then
                  (21,0xab7fbd5b276acd0b56239aabe5d55a56a6a3750901a82ead3e57e9b0bb4a7f1a4ebfd245fe90e2346843a245cd105e683ad33f27d9f7a9cf49d6798e73a839)
                else
                  (21,0xc4518e216770a0b385041c16e0e06997018c3790a5ba138dcae46e388370ecfb8188dbf4eed8e8f6c661b278ad7e896becff5e4a7aef51d75f5eb2603572e5)
            else
              if j < 108 then
                (21,0xd97d2ec357760cbfafbe7d7c54ebde2f5e38faa901d182be770273972f99cebcbd84e4dc2f2557b92301c8909e44597213c38f95bc72ade31def14c078a463)
              else
                if j < 109 then
                  (21,0xebfb9f485df9fc17cfb9be43bdf195cf8bf83c5925e2974f1491787c7bc39f9e1b6df0a4178315fbee01dec24ef536f79a7bba105dc790ed7227682b3b396b)
                else
                  (22,0x83c7060ea838270fe06edb817e1e030997f0d45fba197e5b85f6ff17c37e5ee0997b8135ea29779dec5e697f793305e468578c26de039777a425de4ef77213dd9a55)
          else
            if j < 113 then
              if j < 111 then
                (22,0x944c565001593cafe4a861918b0e3ddf78f07c63690b8cc646310d78b4ca62cb8b8ac6962acab89e096267098805761f4338709de187dd8609ee1653f858b0e0f4a3)
              else
                if j < 112 then
                  (22,0xaee7f6aaaabaa78d6a561da5c22e93d6da4388690c3fa21a468579f9fa00e7a4e99e3e86784539dfd56751179c563e711579c3d7e6d93599c02e59ffd95f65e5476d)
                else
                  (22,0xc44b670e1fbc36e2f023c9c02e56ff6e9befb8efb745beb2a6f446fbcc3e6e4851b82b0ed8e8db574aed553db4ef2ed1e8bb31b0ecadbbb28186c5defaf0b76bbaaf)
            else
              if j < 114 then
                (22,0xdef26f7092ddaac9766b21d959bf5b64fd5a2a752277d3120f46781d075af3642dcce40731543cbfbdf2de41ca766f26e15c96877213c1c71ee71a3e3c6205715fb9)
              else
                if j < 115 then
                  (22,0xfee927f687dfd5077f2ee1fc2777da593f4a5e7cd2fdf2fc3fcbd31f23fa7c59cff0a007bd847ef5cdfbd211ebdd4f9cea5e67fdf919f9e3d2b787c79e1482f851ff)
                else
                  (23,0x95fa53263bbe421e0c74f778d933b1a95be33100c653718c435f1738562e55dc57ca38a6dbb1406ae24558c414498761e30cec1e199a7c2b20d84150b07ef85fe96fbfbde3)
      else
        if j < 128 then
          if j < 122 then
            if j < 119 then
              if j < 117 then
                (23,0xa4a12f48da3690c3fd1f2fba3cfcb4776068ccb0d16e8da2ac1f445b7e83c26d0533f9f93e73e3c1e75117ce23479c3d7f3510866817ccc4afd986f5730160e5e64dcb9b47)
              else
                if j < 118 then
                  (23,0xc2e2878382af019d0dff047bf03d37a2376f37efdd1393b8767b70894eddcb0daf47bb24bb363f18ec65f4d8bab7accac3571dc6ac647d54903aa47835344a6a4233d2fbc1)
                else
                  (23,0xeb4253d41fdf9b5b0f34b57e6085fc8cfc765f90eb5dabd6b683ad1b97523b5e9dd5dd2fe4fa5810f4760de8cf03d1925fa0829734104e43b61c65fcf8ba39710178e1f82b)
            else
              if j < 120 then
                (24,0x8e69098befc18bc97b8b748f8b381f8a6dbb8a1d0f8a031f8915d58868b58806f7880573863185853af582684f801a558005ff7faaa17fa5bd7a7bb378cf8377ae6f7723db766955)
              else
                if j < 121 then
                  (24,0xac5dbdaa7493a9804fa8ffdda8852ba7b187a79543a5f1aba3f9e5a235299f99839da8339af65199517f97368d94d55d92a18191e53b91a8cd9184e590c0198f313b8ee7698ec513)
                else
                  (24,0xcd0ee9cb2733c8116dc7d9e9c64fcfc45187c36931c2ecf9c2e285c23d2bc14c23bc5d41bbf133bac469b7cac9b677c3b4be21b3237fb278a9b16731b02945af1aafaf0135add887)
          else
            if j < 125 then
              if j < 123 then
                (24,0xe90c8de70ddfe64cf7e3aed5e17ef1deb7dfdd4d87dd151ddc7f2ddbf241db75cbdb57f1d96721d719a1d66787d561d3d418cbd3e84bd35713d25e85d0f387d02367cf4c21ce6563)
              else
                if j < 124 then
                  (25,0x8ddbe6c5db1fe245757100ae5872d4bc35fc461087d707b9bd82f319c0f105e056012fcf0317e5d9fbf262e5f5a5caf8e75f7aba97bc7d5f5e39316ef6c45776073bb947e5d4eb6ae93c4b)
                else
                  (25,0xa94cdcd47e1869a2793495649a3faa0d11a94688c3db444c75a11576d05d70679e59b398d57997f7dcc0a896592fc32b83ab95b57dc9de51e4ec88f2651a7924d74c7db8263ad0231d021d)
            else
              if j < 126 then
                (25,0xc3aa2be1d4bcf020f737e5db5bd600ede61f26f1dc23705619b80023dbf6e66d28c8367c339b37b58d8925e6bde70f5ee6abaf67a3d68ec2eb333bb58b52fab191dd574d86a71e8353009d)
              else
                if j < 127 then
                  (25,0xdf572ceed0cf775c8a3baa92ddbabaaed5010769684bb2ce43d7df38eb1ccef4be94fa52779d1925ee811b373ee0eb9d6b3fcda517e58c90721f0e38fb3d1c65b34e260c270fc15b87c71b)
                else
                  (26,0x856355e09a13d81e46ee02f0e1806146dfac3d57cdfb65f30b797c02275efbe9979351c5e291b578508b5dd81cd767077dd2ceaf74aa0e5d262d9748646dd0f3c373cabb5cc402f72ecbadc0f5c1)
        else
          if j < 134 then
            if j < 131 then
              if j < 129 then
                (26,0x9b03d166ada4d9a4b09668f3859a31076625c41986f5665ee0c9972a54659f3619651c2e57a13f94e4f8651c24593758d63b88bd8dae4f632a1678b2e2c62a6cb18a861c622ab9186b23a61897f1)
              else
                if j < 130 then
                  (26,0xbb52a2eea586bb99fc6ee625dbb92e5e6dcfcd9b633e86c7dd59ace98a6b1f305ab4417ea91ba9a96d93ea3bbaba8c00969ea347a6edcf696316ba518a668c7ac5a2352867d26ad9f1e0de76625d)
                else
                  (26,0xe34b77f88e0a3e21ce1f7fc3e5dfcbe476fb611da5a12f5ccf29d5873ef4f4831d3114df3eb019cf480473b4853cc3cdb7294d07ca1c417280861c97c72f1e719bc6e1d87169a63c0d1d06fbb5b7)
            else
              if j < 132 then
                (27,0x93758d32555ade49fc65c8f4b258c81fa317eafc62f2054c5b706d8b67b23101e12e201910c388ec3870a05309600e6103642c1b4b9d82b4553047a3ce01aac1be616f17b4c8faec5b7ddcd6d6fb8d8ccf)
              else
                if j < 133 then
                  (27,0xacb9503523e696a2e670d3eeb65a6bda874caa936948dedd288e93a3f974f4551d1683a95ecf92d099ef439f3dc521e7562f7cd4f8f99a4835b327f926646a7fcc2eb33972a54728ee8ce516a6fc9feaaf)
                else
                  (27,0xceab41b97b09072f42bde5c567bcb009a394a683f21faaae3f8c3bc7a48bb8b4d31f14f030e2084bfc29cab383c8c0f0658e2e0888b5bf8e9d77987c8ef10b79dcfe159b83e9a76dc656ed7201ad6ce001)
          else
            if j < 137 then
              if j < 135 then
                (28,0x84087b583473ab7f97d357e3b4117daff257cdfb637b3b85d7a01f7779f6f5b78d7fbf77bf3637439e9d742f169740aedd7195cc1713b1336e19cb36d0f2cd6bfbdad6b288a1697d29d6949de3689b78967d6033)
              else
                if j < 136 then
                  (28,0xa7a3b99a65b345a3f974da3b581ba1ebbd19fa309f9ef95379d8753b991773d96eede7960d11d93758d191844d58e992a98d933a18ce1b158a001a989d2eed89974d987d0cc187693df874e76f870a0518671321)
                else
                  (28,0xd5dcfdfd460d29d3a67efcff00efcf19351cd5f02fcb06149cac0bf1c7fe005c6d3049c5c50bbc013c99bfdf5cfbf040f1be490c9b9fc2b1b4bd067b16393dae59bf3ae3a6f1aaf03d7aac31fda8e5c37a8d41a3)
            else
              if j < 138 then
                (29,0x80fd059c023346dfc095befd9dc517e17514bdfe0e85e886fa6f3b6eb179c5c60bae61d9dd44b116e8e680373f3098b9d6d47dcbef842e4092116f967dab7b91685bdb8b52dc54cc36c378edb5c774b5ad17c62d65346f)
              else
                if j < 139 then
                  (29,0xa477d19d1c52e466f243df3607a2998a9cd2cbc0c91e54318d323915df90c1121c6ffe1ce3715c7b18044af8bbe59bc5d3294e245bda70c4cbb785b8b43c2d8c55e1439433098a0c9844dd0cc1a39d560b093770426cbd)
                else
                  (29,0xbaad397dca04486e2dc7736ef0e2fb73cf71daaab176d1a5c9767218c9b383695d8b1c9e6c51690361e19efaff53c6d7db0ceebe353c35d9b1e5ad80482d6c02036ad6d2bb55647dba9cdfcad3d1dcce9dba5374a6e371)
    else
      if j < 163 then
        if j < 151 then
          if j < 145 then
            if j < 142 then
              if j < 141 then
                (29,0xe409210f191411787084cbc20d0dbdf8fd2fee3c76676b2e20facccde5d5bdbfcead62b7f5581413a599261d1b2b82e6fc59bf208b7fb8c1fa59c5fad76e29b79d70e96df3800bed5bf040f0df1f7116f660ec779ffdc1)
              else
                (30,0x8ffc45b63e6d6758dffc396364dfab8a86eb4e28812598916f6961fd5dfd85d9cc8e1609a8d83b27c6e0d0ca75832b45c60a8924b814f864e01cc4757e175145f6842417d52c7e5e5be30178ac84fdcc2d21172fbe10dc85cad3)
            else
              if j < 143 then
                (30,0xbfccc1befbb6d73bd983b1ef21faddb4920086d17d0afad80406eaea7c93ab79d0be97f7d21a03fbe267b5a9419ca42e966cfc5019b1d8f8e67f597d97694dc65d2c3cf961ccdb64e919379273dd0e4888cc791c8aef641d68d9)
              else
                if j < 144 then
                  (30,0xf0957a1fbb207ebeb94caa79a66561e0c0a04f781de39db76a2576a9a3a1d99e217f602531bd7d6e6d75999bc9d464c55f4b3d921d24c47c73f90445cdf3f0673799cb7ccd332072f42bd9ca762bc7275ca17c71662e7051b9b9)
                else
                  (31,0x93e10f0326aeb596436999ec83c20118b66b5df155aa94625e18b8c3bea9a386ff2eef0c4cbb7614bc0a1c29060e984ad245707b8e8860d97ce8c18ab1bf80facc4aff6a5f5dfd47b3fbf22b2ef7d8ae0baf79abb95e916557bcd25c41)
          else
            if j < 148 then
              if j < 146 then
                (31,0xcc25146b972c639729d8af0e2384281c22e226783948b17051b9b8dec9bfe9bd2d6c6f7886a0ceeb72b16dcf81bbbb73cf7176824c2d6c3ca635d8495943ab7d410b4e7ec87e9b97bd7d3596357a47cfe7b32a4911e62a734acb0688e7)
              else
                if j < 147 then
                  (31,0xfe1a0ddbf64bbe87d8d05abfaa7c567f1d2a1e7e1ab636fbf385c3f7ba4773edeea1b7d78233c7a0fbe97f1b6d7fbe1273be7c084c5377e5bd58ef39194bdbc3fe43b39338775d65d68ea968043d20e6e2ba3effa4741ad908e6699901)
                else
                  (32,0xa9ee23eba8ebc0c99ecae507961a27ef9567715392d1f0c9921e4001921bc3d191e50ca790dfbbbd907840218c88edc18b8e43e58b7e8cbb8b2c7aa18aad54a185b8b4398521b97984ad245784912b818397f61d82043527806f53ed7fea9e61)
            else
              if j < 149 then
                (32,0xe0426299dceb3ca1dbadcb93da6a62d7d687b26fcd1c0f27cc86b3e1ca6fe7b1c8c1845bc7e27c37c6e3aae7c5759b7fc53c0c21c17b8865c0683f41c063913fbfef6445bc435065b7399a03b4e689afb246dae1b09cd2e1aebbc991ad329565)
              else
                if j < 150 then
                  (33,0x95d9ef69ca3e10c6e41336fdf19f1c3e58c8b6d2bc3fbbc046185f3fef0136b91b801480c3bff54f305fb190b5efd51dfab7afe7237bc56427dddb2c95e6ec2ca1c575e33300ba03878ddcf062c32e69dafc771b6d7fbb84e37815c202df92e0e1ffef)
                else
                  (33,0xdb5d8a32ed26619c7622a89c79d833badcb1330fee3b72c44f1230cbeb82f064dfbfef6445df6911356ee975d476e05e651b632d915daf143076d1e313fb647eea69b198c652d8615eba6c05255cb5a0c522fabb4d470d1c54e4a6881754b743f1a2d9)
        else
          if j < 157 then
            if j < 154 then
              if j < 152 then
                (34,0xa6316e52e87c10d49a00a2ec8e7b2568659d8ad29fe6129224d92f8bd0263dd97eb58cfd20e0e2eee744f8a88bf1962766a7e7896ea058622687cf586a870bd617f86ab17d661cd9df4c874bf7c95ff185f1f9dd8d7c102030ddd70e36172a2256f5c6db5fef)
              else
                if j < 153 then
                  (34,0xfa4bcb94fc68b0213f0a05fb47b06a55abeaf645ddf8b670431e1273be6781445963da337a2075d70eaf1d20cf0a8740cb57b3cfe4ed6c73742fa63c9398c977243366efc4428fa4f0c823559c0a488ac6fcf2cde9ba8623f86c4a37621b05d123cea3567e95)
                else
                  (35,0xb6aeadac761ebc80a6bc374d26d740a0bebaca85bbd353dc47d669c9b851cd318b7297a4ab72d4745276360e8682200ad03badeffa03ca5f8b35a88b76e357cd752c670098c38b574df0b169d26c9e178e0004c2d3a97ad85269903b00685c2860031bf3abf180b9d1)
            else
              if j < 155 then
                (36,0x995200b4d90a8b32ab8fae3bc138db57566f881bbb119880c806258295e5b6181d9e9a577e4f0fabf7d6fd08597ca43f5057bdd8af5776ac0dc3b6b3c6f16169067854168774a73967f276b6164eb7a7d164ccf773d64c534f7560b8452835d2ce16535bbcfb9ed5b702807d)
              else
                if j < 156 then
                  (36,0xe1273be63e0cbe5ee5d5da1480dd2fa86f59d2da2e52dd03029eb9cb1cc6e33c7da307dbc6580d0f9c47ccf531c3208d563c2c9aaad5c1cad85e1b60ab9a59b1b95b05bab9e0153ba2e9d8ff5a2c3b387ba0c233b0fa05380e3d9e40609419d3c13b019c3d390699c37e5b19)
                else
                  (37,0x9f38252abced67f516e74f04ec0738c6dcf6d9c37e5b19ccf1c6156e65941ba332bb4121cd8b88fb590c47133db6e1ad3601a70ab7877cd83847e1e1c1befbd1960a5796d830203c5ee580ae19774bdd22cd27de2f80c7eaf05fb3bf1770543891baedbce945cec4ac4f2e381ab941)
          else
            if j < 160 then
              if j < 158 then
                (38,0x93eab953363ce99d11d8ee603c2be2296314ef7f9ed16f2df81688b5d7d8793b79dec12b117b7a7e3cf77de7db6f6517938bdbf2ddf4574b01768dbe591dcd4d1263771b6d7ea15bb95883ff69c870ded59f59f367761e6ec2f55774baea315da78965a56f61b70a15221e3134d418866739)
              else
                if j < 159 then
                  (38,0xfa77a83c8fdeee4a7d5f6c5eab0b7d3277d39bf44fcb5b77cf762a225e8343529c79e2b59af5dfbe910b177ddbf780fddcac41fff4d4072925c80cba7af71cf13d113c51fefa0c6ee975d463a8954a30368b0ece1eda16df5e8d68315b3e57a06a3d253e77b7f9ff39d29208986628a10aeb)
                else
                  (39,0xe329421b83bfc012d48f772b107ffee9ecee569d39785ece7846695b6bf03e448e0adcbb433bbbb67fc8d8a36078d28186befdf445dd74746def1a5ae6559b34884820bde8a9ea068ecffd1abc439ac0814e8335646835465503585a8c83db340998df59e11471aef217f1e1a0ee0fbdc0ecf4d2b7)
            else
              if j < 161 then
                (40,0xedd51f98d1ebc929493deae40f20cfe6a68931b9e0904056efd9aac64d9fc9669d1d85b9ad8070b5b6b91d5eb5ae0a2fcee3ac391126e99aeda67a9d9a269a17c190cd795f5b907b38d73d8a3293d8218138cfa33d7f47fb378579343a614b78be031fa7767c294bf3754680b4a17464500cc373c56b35eb)
              else
                if j < 162 then
                  (41,0xdd5843218eec0f63c3aaf31c650192b9884aaa2e3c26b537fb3e0238679e0ede5d9deb47605616b137a8954a3034d2bb447defe934203f9873d3daa5ca99c3f9eb049cdbb220079e67005c99b72c9335a1338dcc38195fc6487c7d0ae316e27019f0ee2eaa8f37aea83aa81bd5e7a59125e89f96b6eaf44653a1fd)
                else
                  (42,0xf2106a2e39f94b5383bfbd12892eceef2a050fe537c72365ec4a6dab8cd8e69b5ce5791f06bb3227d827ac40e86c88e8ebd5da88b9e7c157b6f67750425ad19c282dddeee560abf40e7906f1d155f637dc1b961b82de7d3f5a607d00e8eff7a826046635e88ca743f97a20120f305e2fa469729725f7ef7f35bce8b70d9b)
      else
        if j < 175 then
          if j < 169 then
            if j < 166 then
              if j < 164 then
                (44,0x9449a524cdb94326a773a7924925b6db7902b063c72789ca8ce2c618434fac95bd8007c71084b7f25a776f237bac692211178a178697d36cd469d4a7d689449767775c59f59b96f581585ac4db53c3e74682d501d283dc014f8ba983f214d9778c8df14b0ceacd13b43bf2ede73b43538d52be941fb165ddb3408102040813dbcddad02b)
              else
                if j < 165 then
                  (45,0x948d4bb5b89ca24d29266de429b597dff71936aef79298a5729f4f90c265b583c626120e85b30170526e304f7b7ff3fa7deecbe810611ec4df161918236ef49f85034a3769ef75f735b3f5e78235d59d3830173cebd7a3b7c5095ea47d47d81aef700612ffd6ee1f3efe2aaea6f68480155a612f9868a9f116953fd5475eaed445a9f9004882d5)
                else
                  (46,0xde4b9fb2d7af57efeac9857d169c230470743d7d355209ca648c8d09f70acd918436db8589407e2cecd45f06d963b2dc0d4058269c39e6e37a3996698d5ae5e4988f55af0787bb94cac97e1a216f61dbb842048827485da7bdd7dcd571cc673a865dc5227861a6b6e071d0b084db39a3ca6f3564067894cdd57d6fa472c8958b2b124e5bd5471ed56e6f)
            else
              if j < 167 then
                (49,0x8471a0c78d3ac0292de989455c82700098a6ecb82c87a768f60eb847af84eb03c8e445d9ad5e85abb36212ad7714c109854d61ed4312f4a5126949336e50b4caa00148a7652867a8b4f36cb1ae2a5609b41946360b5cd00b38682b96646289986b112f14c44ab35996892c19899fca89c2cc86e564f3aba082a69231c5e587b39918b561aafd948269d8158e4a3f501f67e16d)
              else
                if j < 168 then
                  (50,0x98518b92b7b0648f5b8d705fd90e5badf804a63f571eb908d38d5835bdce84e331d6c997699872b503df3afdfc9ac8df952b7b94d9ff6b985ea8df54a0d4775eee6da97c75caa373ef75315f5fc94174af56df59958d6475a33fe38d9055638fae41f10d58bda1cbc50252d9787f4a4dd4a679e71262cd2325acabfdc7484b89590579d1389848e68c943fe4adc06c2d08eb389b8981)
                else
                  (51,0xf703ff336f51788c4b3954eba7054b7551e2ccdee17feb89621b0e0a9f40843f4b7ce9e043bbe957993a98cacd2744e11400d1a3fd1d6e949bf3f8fbde0e2c7e73fe5fef727ec340df30ceb9d80452dbf338d6fece5515b6de5d30b084dfa11b79af7034d8376f280931da4a2d2aa3612e359587e4c7cde9c7adbeb32b1ac8f58bda1cbc5022ae5855cb7749d44dd7b41533ca6dca3c5b9a3d)
          else
            if j < 172 then
              if j < 170 then
                (53,0xc0c14bf191d2fdc58e4ea573996a1f4b60828aa3406c9bb75cc019589be293ed04ca8a0acd2c31864ec18fdec7fc324a5780f3029585821f86cc9d0b75893d8d44f0da6d59938e3532cad28ce5d69db587054fa0421eaa4dc51559e5854b101e6647286a013488f1c4fd4f6b3757062e1a5a5f73fbea925217d0dd20c3828fdc6937b11bf473a2354dd9aaa1cc8cad12e2a5000989a0b32367c28d8cadc46b)
              else
                if j < 171 then
                  (55,0xacf3833ab4afaf4e8a72e0180ff69a5831a7b69efd24c323e8d58b19090fd6a2837d71fe501095d201e1b61accd7845dc2d0528b657c9d828a420d503f9ae4928f9a1405adb497745c864f3b349bc075dcca56448d7ff9980e6c25a30f5dc19ad45c629cfb04cca5626f8a4fb413493ee4eac002f290a95f72cf38cd0ce14a3b381e89fd245d3bb17a5364b9288042c0a6ae924023c71cccf9b66c76a08299cd10505d8d17)
                else
                  (57,0xf0cb61a4da6aa2ec70b2c3507e8defe90dcd69ca22f7e8e53df45d7f3b7358462af557bd9f7488be0073aebdd5e6e3a9a1fb5833c5da04a761a2735f44b5a23fc97e272ce397d1e36eca6d138d7eb119020db4ae1c9888d5c2ed84f10bb4e73efa04985d94b28239fa5882b9c504a39d8c3554917af1f25772a926191f46ac58542e182eeded07e8ee9da47b74ad944afd27e3085d69bf5c8ab1e6d3bcd6b038428de29a57babcdc75343f)
            else
              if j < 173 then
                (60,0xf2daf5e1c164465db403ff2904efdfbc9c53cc718341daf82ffe389f0071ae6f415b56c8793ad6aef9ae66f0d18f5d332914e45b9812118ecccd679377abeeb77dfcbf973b13ab956e19e96f8a564f24debe96c70b2c3507e8dd65225066868d18751139fa2e530365475a08c94b295c9465970bb965b73941452106a81fcd1347b11bda6f00812f2714f31c60d072a7153ef67704e9292bed2f79d942f23a66908e3eeaa7232cb85dcb2db9d2018504b3319449)
              else
                if j < 174 then
                  (64,0x89a471ed877eda63676d636b3ca58a49514862e066c1faa94c0548262ccf918149487c6659c42fa93d5190b537b93e753becf28d7f5360c136a614cce0bf68df3226d1c83a2255e130363d9b37b2b1712e9b34551e43c1992ad220c55a6b5fab22dc352df574d59920b9c8c240f4e56f1f735942a1e0fb071cd0d6b49a4aabfd18f80cca0d16a30716e2a8bc6d7822b515b3b44d6968db4f139e27d83585d4d512d9e6f08a4ccd3f11236779b09c31970f5423cd527f94df0f4718e7f062a309)
                else
                  (66,0xc0b1937816e32e81eb4580f14e5ad91f19fe726bb05862bf9e46b2fa4b161c43658e920c689a54371b5e7e38da15b35c2cf6c6b6bf2110668835928ed51a92e45e7f644da3907444abc252665bad7ef75ff9b491ca410f692d9c5d09104a53dc26ec114207c77ac4a0c8ad505361ccaf51952dd3a174705961bbb69cbede94d9e5ae2a4f2f4eaaba0eaa1739cbcf7f562250987a52e4907b9ab43c7754ad6dd2083e7960992ad39f7b29374d77ca5f1bbc72b5e7f852521620ae1b52171c8e920c689a54371b)
        else
          if j < 181 then
            if j < 178 then
              if j < 176 then
                (70,0x8e83558b03391f8c25c3b8c480d7b7480a55aa827f063f45af2c55b19627678dae314d3a174705961bbb69bca7e3c70a58f1c0a4128cab0672d806806449df0c636ba2561a3f268af12082a3d9263c90189c099199fecdd22c906e5f49331cffc789772a779a9d21011da9883e215a065c3c764880cfe18d040791cf57859a9e8481e7c7029765e400a078db166bc998e386ea0d945678d94285d46438114a647315e59d49194521f21d3257a5772712b6f6ccab9191acec46f6001715ff22d6b105d0120c26d88977c391a6a55cf7e82851)
              else
                if j < 177 then
                  (72,0xfce9118d9e0a2d0a4de5df7f19a1ff451de7be0b1b7aa5bc3c4af5bdddddf34f5ec44863a8891c13087c69ca4b96d8044e2d434a4b458895b733be4dd8b6278315dbc18dff9f9ff182509d937c9544892f80a5f40e429f596d6b7fe4010d4e3db5470178796479fad4b5a83d72ed024a0c1b4425216b1c43c28cd532dfa163bed67edd28f4c24554d9a6259ac881db795182d8783721d3e8db4357f36c5330875cfb43521445e05795d5cf311e06be9fc32e04932eaa57aa353dce829f2d29f561f0759fa87d2b632c4ecf1b5c629928758ae989decf1a6d)
                else
                  (77,0xc0467abd7ec72dbfcdbd92fd90ee8f748428df5886e5f0abb04994b1d2bb1e8036f70c6a05a6355bf8909e75d7788f25a4a5a28d628fa557519d1f91b4a413e4d5a9f168e4265c636f4239fe4b44c31b386e0b56f6470a11bb0455f56c7352c74bb779db55e42e753e824450ef94fa64360833519f67eaf2ddc0aa28838ab8c6b65c05f77eccc441e15fb9d39785d569e1eab0d866cb02e23aad0f4e401b35427cc015a85da25ce58386a5a4f942ce1499571a54865c16161f88a53885d6bcebd0a8891c13087c69ca4b84741aac5819c8fc61242335769dac213f27d360fd354f7c2b2e1dfa9f)
            else
              if j < 179 then
                (82,0xc3c7fd6e35f32cd291496d1084c469b6aeb8f4373a857a9fa7791f852c087e9a68be9fabe0dfad8cbda39b5362ae80ed9282f065b37669de7bd60a672f56c7348e6c806c8e691c9db01c4129872535adb41b65ace012c915ef7cf3c4568c151d07b6a7784a4514c50c07f70549f8b78d64edc03f1325eebcdbc6153936e0c037b606a0b77c46ad85c908f1e44aadb491938cf6ade4d17fc76d6c5801de544923d7566fd9125009614a9a84efaaab444e1c40f12b0c7dbcbbd0d1968a117319c34ef4842332ebacceedfe714b4f07fd53ef89a81d38b11fc1feaa2c28615eaa6fbcf067f74854be1e92dbf494198445cb804ee79b1df1)
              else
                if j < 180 then
                  (89,0x905042edda4609de2e76beaeb97789015ae2570a13c2d7266a04ccd87d2deaeb78296ec32f3831d40770f5de93f8f5b47dc85c673c4d6749f038b17a81a92c0ed6ae74f804e83f54d9322b30f7b26237c74da718c06fe27d712972236a9a18179616d4b4908c979a8a32f823388c1e45f05d123abda97e3c7359a1e87d6dc201dd035f885f10d370c41fa496ae0af94a985f05d123abda97e3c7359c21b5b0b3ac993326befd160dc0a4ab1b13b7eaf30f9105b9a49ef67ecdb418c77c82ce1f4e18c8ed1fad21b1c11763340e5e195cd6accbe082431e8ff7ef1c05fdc11040a5532daed6496f720e8812e53aa8d43a199c45544c08b973b937e1d1981ce48e0320a305873e4c07d6ddfd)
                else
                  (99,0x81b2711007d9b0ecf98711a72e5e6c6a6d1844af29d9a5d605bba74ed8de93ca889e48baf6b48f0a376bbb06e1a7207d7895bd6301d48ec72ff74c4b612692877a3d36fae8a7584a11a650e4dafd8044e0503b8b8bbb08ddd3a76c6f49e5444f245d7b0cb80a636aeb70b290999db1a14ee4dc2f6b71cae4830d17ec1d9dac3ab8ab63cbc555335781853b1e87c0e89e93be3eae302fddcbfb366f16b7bd50b3a202972236a9a18179616d4b48404002803a520cb0d68d52b1a80670a7526ec649eb626c40d50091bdcb66a8da855c69931c20112a940bc4755b13109b39440218f248ec477e7ec34eacc080363ab3f273cae28a4aead29004adce6b29ffa84c085dd49e0091bdcb66a8da855c69931c400f10bdc4d0111f959cb4d788014666da7b1af0f6cfc8d773)
          else
            if j < 184 then
              if j < 182 then
                (106,0xc4d1ec9e9cdd28f301e11bf8c26d1f6e087f453c3f17a4721961d91fdea6bf5b1f21ecfbf786b2a5e5c9eee6ac0e7c185020da9acf5492538c7460e66aa3e9e1b45fd1ba630342baee6c110f985490d437e97198237f1e2781f065e3c4f14de9e97b49ac07b8bbb71be525de223f7490872dd06e3e6fbb465e6ec827b945c8fc6c710dbdb15ae936e02309600db2f8f9f8244a85a5d388e6a23290842609411102a2fe0e645accd7f43769aa428a8492821a7fc25a8eeb121c90771aac840fe07fef81e4b624dc0c279270c80f68d09558b8005f02c0f5f6e12e3e1d8f8341d5b440b00a9a10ab8a9c1e99a38623d01f0196b7d31e8efcbdfa03e714071fb1cd7588e3adf7e05568a50162d04b49fd7b46c74be6d7fd4050bd81cfd1c017bc526725e2101310fb64476c55c64eb8379cdc04be0bdc903233887b99559cfd)
              else
                if j < 183 then
                  (113,0x8a3952b68e4276e10889e72f4e64be18feb316a71836cc269b59e82c5a9b32739c1ecb72a1466bf194796c770d9e4aeb6fa3fbfef71b75d25319f07cd38b586771a9b59a14a7396ca3293771ce48718065900b220497e08b621fa61b1c3571b664935239b87557733c6a7622acb5cc60b71013cae77f318bf85aaaacd9dd7c85fa3e61d92fc666eb9531ec8a8242a40b00f83d1322198b30d822cc610d2e10f6acf00b34e4444494da107163ced6e648d2d8c91908207328362e3100a65eabc74e5b06be8f8c18c41170ed27800424d3c11198160c5628f9e181a47d62f8b421854104b0497ef5c0f15682b9fa6a462481da06b024642a28a1a9e6e25487c0ec1a5dc4e9912c789f3d87fe14e06c5c62014cbd578e9cb60d7d1f102c61c354e82d2e2441d7e11a06c8117d5b6cd9f22b244fcaf00ed52406aee3ee92f1381e61adc70ebc52033e9f4a6ce93004e2ed7c934f31)
                else
                  (128,0xb7abb712ee5f70e9960715b43b70dd29afbd80a297b9d95b8250b58e776b3063689997f7a70135caf2dc932e0aec3633399ad992c319c24f90e645ff0439dc4124a1eb202c48b1e21a43cec09fc401b50c0e680ad7cbdf18fb931117d1d769d108fe513e050c0309b0e04b7bcec2d423056374e7d9ec4fd5c62ff8b7162657610384fde6fcbb1e3f977405b546d7f613009012a7c6a7b2c66ad655c85177e3a5007bc5af0e0087620bf634e128c2520b002b713dfe68212593d39768b9d25387001aaabc1e51e2988c1890cd51caa6e70008e96d987e6f3eda8fc468cfdad12900080d8b42b45f08d64f3cf964510d01000572ca737aa9b958c566cc75bb0e37000411cebdc0a72d49e9173abad5eff10003bd1492b428f3bdac30b4c83799e90002bbc1c25edb5086079e19fd0d6c4100026b3a1865cafcd35e52dc52a617810002077da329ef58ef9ed1e300bc734b0001c9195f0a199dbe64b2269bef7a2900016bd2af691805896ec1780464f0a5000125b39fc62a478cc2c59a84a1bdc5)
            else
              if j < 185 then
                (155,0xd9d2ea930ac8a74789ac6c267dc208e18547f8305fc573058fbd94799b8a6622cb816423bd131562f45be09b2d008752fd1908f4af27bcc31575806222c0ed5ed54cc1d3da4f88b7c8d7d3dc90500a52103fe74c58eb76c553c776079a3d90c84600b8947e7221d5eb44a9a489954837f56243c1400e80f43b940cd64e3ad142773fa8db38a7e3480179f6aab2ecf6eb83bce4bc12be5efa88d6b5000488ebbc66e6acc5bb517df69ac9eb8a49e22000237d52463a71050764c8f67af594f848662400007f7b3135d389798f57fcd3601d4fe20e28800008f774333be12dd7f99dfc9a5f314255e1100000aa255296c9f5fe5241d0f3f398d860268200000aa255296c9f5fe5241d0f3f398d8602684000011523724aba22c520d71690fa9c23d6e978000018b92bcfa178fbbe864b1830350148642d00000307092ccf7ff720631bc09ab06fa5f1f4e0000047dc11f7047dc11f6e08fb823ee08fb824000003e60f748e66643ce2d26406d63ce05f2080000076c05138c7f33eddc6d47282f2e16a3cf000000c9e5624590bbd85792b024dda2996db2a000000f2369bba80a99373a7038a09583cd39ec0000009631d43aea3a0b70a36a1a6073a1926380000010ee6137dc07b7012f629f2da0c5278b7)
              else
                if j < 186 then
                  (183,0xfae168e5fb3992fdd319da651214f545f09534fe28d0c726b898026fd19cedce23d6edeccdbd665dd0ee427333c5d702f5b6ebeaa31f8a6325ae035a7645f18d963ae6b9085c5e6137b48e66a7aae6c95c86ab3a74874d0c2c0e2790b02a49c3e589482f585ce1a31677e80a4200ce29c2102038eaec25ac9aade02b7caa17381312cfc36d3db79dc740408fda8b887cf4f851e86ed7bc7027c75ba1251e030b802609c8e5990ed42a7751f8cf0e86bca78b801036ff130047729174f451d877b5da2496c50b16a473d58f17ddde00394a11e87032a903b924ede83d5efb8dba63dfefc24c0009f8b1d321703f561b1142e015fe14387b5ae7459948000d71e9a4728d43ca3a4361111168f69a034515df891000084c13435a8fc0e564f077c6d8ff5ae6db7243216420000bbb97c1d9034b6a8d1c9984dca8eaaa6032dea113400013e6eef6402161a6f9d11a079a3fdc836561bd306280000db59cd8983222a7de7fc32e5952d6556b26eed5c7000009c96e4e807b6ea3221b0850163891d6d9e5556f4a000011fef4020554f87253d8c665f821382644758865a4000012ac29e11d3c1fea19f0cda000dc54a93580d157d8000013ef947d789b5d3649b3fb9c06c67cdf0ed41ac010000013a24b40b2b71474984a6d83721d97666a83a2e82000001d7b96c16ef585b65e968397889a693b72f3c602c0000016c351cd0cdc7d207bc7f8bda2339e5699c94fa28000000b66cffb7596a5378a3e71576ec940a339914ec9)
                else
                  (245,0x53f872c9bd035b4382781db0e5543a6fe2bf8d73ae66b8adb147555e345f4c00000140e0252a65bde1c38f92edaf532c76f89ebfb3c2c568497be1d68320000008d7576b315b3211054f8c069eb328e4bf41cf4668df2fe80c2adcf90000001c71048d24ede4ce5707603926f49a41af37d8d1ca5f31dde51e0538000000231d12c0feb4e964558772fe64d214f18d254f8aed27c57d49b79ec0000000010ef757a3531ec01f0f97f3ee7529afe989d4718438cf1e8ef90200000000018f9b4e6e3e1a29451d9774bfe1150ca6b788b2696a490e394bb00000000001c1af2eff8cfa57154c61951e236c400d400f25b0683ea3558b800000000008ca8d82c977cd3cac7a46fda994ce6725b9c797babaef157bc4000000000026534ade70158b8ca7bc6e93e3fa12f53d55c24fc80a5043462000000000001230f82b2d075cb8879e8fe5f41fa508e241d1a7add5a35b610000000000008a43e550f0cfebbb9b83a12bd16e8d6585aac1b9a81e02678800000000000039b4dbf809a2cd0afc923b0459261ce6b5fe8dbc9534143e400000000000004e8bd71596c1743a2c9482d94da422feee08e8128571a52a000000000000010a22722c280f3f012b55e74e91312ef574c5c9938cbca650000000000000033beba358a4496acebe7391f7c4ba7dfa9a757ddb11c938800000000000001621c4c36d09dd98e37de423a6cc63c973f7c5b516e39984000000000000006e36ea11f33babb00e7fcb54bcf9dbac03e9c6a3b84a0de000000000000000ab02bc70650f519070fc76f8a465a355d8e4aeb603a327)

private def digit (i : ℕ) : ℕ :=
  let p := block (i/24)
  (p.2 >>> (p.1 * (i%24))) % 2^p.1

private theorem start : Prefix digit 1 := by
  intro i h
  have e : i = 0 := by omega
  rw [e, show digit 0 = 2 by decide +kernel]
  exact Nat.prime_two

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests49 : List Test :=
  [⟨2,[0]⟩,
   ⟨2,[0]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨3,[0]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,4]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨5,[0,8]⟩,
   ⟨2,[0,5]⟩,
   ⟨2,[0,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨7,[0,2,3]⟩,
   ⟨5,[0,1]⟩,
   ⟨3,[0,1,5]⟩,
   ⟨2,[0,12]⟩,
   ⟨3,[0,4]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,2]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,15]⟩,
   ⟨6,[0,1]⟩,
   ⟨3,[0,3]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨3,[0,6]⟩,
   ⟨2,[0,1,8]⟩,
   ⟨2,[0,11]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,1]⟩,
   ⟨5,[0,22]⟩,
   ⟨2,[0,13]⟩,
   ⟨2,[0,23]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨19,[0,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,3]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨3,[0,1,11]⟩,
   ⟨2,[0,29]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done49 : Prefix digit 49 :=
  extend_run start tests49 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests97 : List Test :=
  [⟨6,[0,1,7]⟩,
   ⟨3,[0,9]⟩,
   ⟨7,[0,3,6]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨6,[0,2]⟩,
   ⟨3,[0]⟩,
   ⟨5,[0,31]⟩,
   ⟨2,[0,18]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨5,[0,1,8]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨3,[0,1,14]⟩,
   ⟨2,[0,20]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨17,[0,2,10]⟩,
   ⟨10,[0,1,5]⟩,
   ⟨2,[0,21]⟩,
   ⟨3,[0,1,2,4]⟩,
   ⟨10,[0,1,3]⟩,
   ⟨2,[0,39]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨3,[0,4]⟩,
   ⟨7,[0,40]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,42]⟩,
   ⟨2,[0,24]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,2]⟩,
   ⟨21,[0,1,6]⟩,
   ⟨2,[0,4,7]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,2,13]⟩,
   ⟨5,[0,1]⟩,
   ⟨15,[0,1,20]⟩,
   ⟨2,[0,5,6]⟩,
   ⟨3,[0,3]⟩,
   ⟨13,[0,1,7]⟩,
   ⟨2,[0,2,8]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨2,[0,50]⟩,
   ⟨13,[0,51]⟩,
   ⟨3,[0,1]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨5,[0,53]⟩,
   ⟨2,[0,30]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done97 : Prefix digit 97 :=
  extend_run done49 tests97 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests145 : List Test :=
  [⟨3,[0,2,5]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨2,[0,1,3,5]⟩,
   ⟨2,[0,33]⟩,
   ⟨2,[0,59]⟩,
   ⟨3,[0,19]⟩,
   ⟨3,[0,1,2,7]⟩,
   ⟨5,[0,1]⟩,
   ⟨2,[0,61]⟩,
   ⟨3,[0,11]⟩,
   ⟨7,[0,5,8]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨3,[0,1,25]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨3,[0,1,2,3]⟩,
   ⟨3,[0,2]⟩,
   ⟨11,[0,1,27]⟩,
   ⟨5,[0,6,7]⟩,
   ⟨2,[0,37]⟩,
   ⟨2,[0,3,14]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,5]⟩,
   ⟨5,[0,4,10]⟩,
   ⟨3,[0,1,2,8]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨2,[0,1,16]⟩,
   ⟨11,[0,71]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨6,[0,1,17]⟩,
   ⟨3,[0,1,12]⟩,
   ⟨5,[0,3,15]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨6,[0,2,7]⟩,
   ⟨11,[0,1]⟩,
   ⟨2,[0,43]⟩,
   ⟨2,[0,1,31]⟩,
   ⟨2,[0,45]⟩,
   ⟨3,[0,25]⟩,
   ⟨3,[0,1,2]⟩,
   ⟨2,[0,2,12]⟩,
   ⟨3,[0,1,32]⟩,
   ⟨2,[0,3,16]⟩,
   ⟨2,[0,1,8]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done145 : Prefix digit 145 :=
  extend_run done97 tests145 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests193 : List Test :=
  [⟨11,[0,80]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨3,[0,27]⟩,
   ⟨2,[0,1,4,5]⟩,
   ⟨5,[0,82]⟩,
   ⟨2,[0,1,20]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨5,[0,85]⟩,
   ⟨2,[0,1,35]⟩,
   ⟨17,[0,2,3,5]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨3,[0,9]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,2,14]⟩,
   ⟨2,[0,4,13]⟩,
   ⟨3,[0,3,6]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨6,[0,2,24]⟩,
   ⟨3,[0,17]⟩,
   ⟨5,[0,93]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨7,[0,1,22]⟩,
   ⟨11,[0,1,3]⟩,
   ⟨3,[0,4,8]⟩,
   ⟨2,[0,96]⟩,
   ⟨10,[0,1,2,6]⟩,
   ⟨14,[0,2,26]⟩,
   ⟨5,[0,1,13]⟩,
   ⟨3,[0,1,39]⟩,
   ⟨3,[0,31]⟩,
   ⟨7,[0,1,2,3]⟩,
   ⟨2,[0,2,15]⟩,
   ⟨3,[0,1,16]⟩,
   ⟨6,[0,1,23]⟩,
   ⟨3,[0,1,41]⟩,
   ⟨2,[0,2,28]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨3,[0,32]⟩,
   ⟨5,[0,7,9]⟩,
   ⟨2,[0,58]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨2,[0,1,4,6]⟩,
   ⟨11,[0,1,14]⟩,
   ⟨17,[0,2,8]⟩,
   ⟨5,[0,1]⟩,
   ⟨5,[0,3,22]⟩,
   ⟨2,[0,1,2,5]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done193 : Prefix digit 193 :=
  extend_run done145 tests193 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests241 : List Test :=
  [⟨7,[0,2,16]⟩,
   ⟨2,[0,107]⟩,
   ⟨3,[0,34]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨2,[0,1,25]⟩,
   ⟨3,[0,7]⟩,
   ⟨5,[0,5,14]⟩,
   ⟨2,[0,62]⟩,
   ⟨3,[0,1,2,12]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨7,[0,1,5]⟩,
   ⟨2,[0,6,11]⟩,
   ⟨2,[0,4,9]⟩,
   ⟨3,[0,1,19]⟩,
   ⟨2,[0,115]⟩,
   ⟨6,[0,3,8]⟩,
   ⟨2,[0,1,2,13]⟩,
   ⟨10,[0,1]⟩,
   ⟨2,[0,2,5]⟩,
   ⟨6,[0,1,3,10]⟩,
   ⟨2,[0,118]⟩,
   ⟨13,[0,119]⟩,
   ⟨13,[0,1,2,4]⟩,
   ⟨3,[0,1,5,6]⟩,
   ⟨5,[0,123]⟩,
   ⟨2,[0,3]⟩,
   ⟨2,[0,1,2,8]⟩,
   ⟨13,[0,1,50]⟩,
   ⟨3,[0,4]⟩,
   ⟨3,[0,1,21]⟩,
   ⟨2,[0,8,10]⟩,
   ⟨6,[0,1,3,6]⟩,
   ⟨3,[0,40]⟩,
   ⟨7,[0,127]⟩,
   ⟨3,[0,1,52]⟩,
   ⟨2,[0,2,9]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨3,[0,1]⟩,
   ⟨6,[0,1,2,3]⟩,
   ⟨3,[0,2,11]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨5,[0,131]⟩,
   ⟨14,[0,1,10]⟩,
   ⟨2,[0,73]⟩,
   ⟨2,[0,3,27]⟩,
   ⟨11,[0,2,35]⟩,
   ⟨2,[0,134]⟩,
   ⟨2,[0,1,2,6]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done241 : Prefix digit 241 :=
  extend_run done193 tests241 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests289 : List Test :=
  [⟨5,[0,1,54]⟩,
   ⟨2,[0,1,13]⟩,
   ⟨3,[0,24]⟩,
   ⟨19,[0,7,12]⟩,
   ⟨3,[0,1,9]⟩,
   ⟨2,[0,2,36]⟩,
   ⟨3,[0,1,55]⟩,
   ⟨5,[0,3,29]⟩,
   ⟨11,[0,1,3,7]⟩,
   ⟨3,[0,2]⟩,
   ⟨5,[0,4,20]⟩,
   ⟨7,[0,1,18]⟩,
   ⟨3,[0,5,10]⟩,
   ⟨2,[0,139]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨3,[0,1,57]⟩,
   ⟨2,[0,79]⟩,
   ⟨11,[0,1,8]⟩,
   ⟨3,[0,1,58]⟩,
   ⟨2,[0,3,6]⟩,
   ⟨2,[0,1,33]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨3,[0,15]⟩,
   ⟨3,[0,1,60]⟩,
   ⟨3,[0,3,17]⟩,
   ⟨3,[0,2,13]⟩,
   ⟨3,[0,1,3,12]⟩,
   ⟨2,[0,83]⟩,
   ⟨2,[0,1,2,9]⟩,
   ⟨2,[0,1,24]⟩,
   ⟨7,[0,1,20]⟩,
   ⟨6,[0,1,61]⟩,
   ⟨5,[0,1,11]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨2,[0,7,14]⟩,
   ⟨6,[0,1,34]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨6,[0,2,41]⟩,
   ⟨5,[0,155]⟩,
   ⟨3,[0,1,2,17]⟩,
   ⟨2,[0,1,2,10]⟩,
   ⟨2,[0,1,63]⟩,
   ⟨14,[0,2,4,6]⟩,
   ⟨10,[0,1,5]⟩,
   ⟨2,[0,3,18]⟩,
   ⟨6,[0,1,64]⟩,
   ⟨3,[0,16]⟩,
   ⟨2,[0,2,7]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done289 : Prefix digit 289 :=
  extend_run done241 tests289 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests337 : List Test :=
  [⟨2,[0,161]⟩,
   ⟨3,[0,51]⟩,
   ⟨2,[0,2,43]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨2,[0,92]⟩,
   ⟨3,[0,1,2,5]⟩,
   ⟨2,[0,6,9]⟩,
   ⟨2,[0,8,13]⟩,
   ⟨5,[0,1,22]⟩,
   ⟨2,[0,94]⟩,
   ⟨3,[0,1,11]⟩,
   ⟨5,[0,3,4,5]⟩,
   ⟨3,[0,1,2,18]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,169]⟩,
   ⟨2,[0,1,5]⟩,
   ⟨2,[0,1,7]⟩,
   ⟨5,[0,172]⟩,
   ⟨2,[0,4,14]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨2,[0,1,68]⟩,
   ⟨5,[0,3,34]⟩,
   ⟨7,[0,1,9]⟩,
   ⟨2,[0,175]⟩,
   ⟨7,[0,2,46]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,3,7]⟩,
   ⟨2,[0,1,2,19]⟩,
   ⟨10,[0,1,23]⟩,
   ⟨2,[0,2,27]⟩,
   ⟨3,[0,1,3,6]⟩,
   ⟨3,[0,56]⟩,
   ⟨23,[0,1,2]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨5,[0,1,72]⟩,
   ⟨5,[0,184]⟩,
   ⟨2,[0,1,2,11]⟩,
   ⟨2,[0,5,13]⟩,
   ⟨3,[0,1,73]⟩,
   ⟨2,[0,7,16]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨2,[0,4,26]⟩,
   ⟨2,[0,1,3]⟩,
   ⟨3,[0,19]⟩,
   ⟨7,[0,1,2,7]⟩,
   ⟨19,[0,1,30]⟩,
   ⟨2,[0,1,42]⟩,
   ⟨5,[0,3,12]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done337 : Prefix digit 337 :=
  extend_run done289 tests337 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests385 : List Test :=
  [⟨2,[0,105]⟩,
   ⟨3,[0,1,2,3,4]⟩,
   ⟨2,[0,4,15]⟩,
   ⟨2,[0,3,38]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨3,[0,1,6,8]⟩,
   ⟨13,[0,2,14]⟩,
   ⟨2,[0,7,10]⟩,
   ⟨2,[0,1,2,21]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,2,3,6]⟩,
   ⟨5,[0,1,77]⟩,
   ⟨2,[0,1,45]⟩,
   ⟨3,[0,5,8]⟩,
   ⟨11,[0,4,28]⟩,
   ⟨6,[0,2,52]⟩,
   ⟨3,[0,35]⟩,
   ⟨5,[0,3,39]⟩,
   ⟨2,[0,1,3,9]⟩,
   ⟨6,[0,2,17]⟩,
   ⟨5,[0,199]⟩,
   ⟨2,[0,200]⟩,
   ⟨5,[0,1,26]⟩,
   ⟨2,[0,113]⟩,
   ⟨17,[0,1,2,3]⟩,
   ⟨2,[0,2,4,8]⟩,
   ⟨2,[0,1,14]⟩,
   ⟨5,[0,10,12]⟩,
   ⟨2,[0,3,5]⟩,
   ⟨6,[0,1,2,6]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨2,[0,208]⟩,
   ⟨7,[0,2,3,11]⟩,
   ⟨7,[0,1]⟩,
   ⟨3,[0,37]⟩,
   ⟨5,[0,1,28]⟩,
   ⟨2,[0,2,31]⟩,
   ⟨3,[0,3,14]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨3,[0,22]⟩,
   ⟨2,[0,1,85]⟩,
   ⟨5,[0,4]⟩,
   ⟨7,[0,1,2,23]⟩,
   ⟨2,[0,1,34]⟩,
   ⟨5,[0,6,21]⟩,
   ⟨19,[0,1,3]⟩,
   ⟨2,[0,121]⟩,
   ⟨2,[0,7,19]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done385 : Prefix digit 385 :=
  extend_run done337 tests385 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests433 : List Test :=
  [⟨2,[0,1,4,12]⟩,
   ⟨7,[0,2,57]⟩,
   ⟨5,[0,1,29]⟩,
   ⟨3,[0,1,35]⟩,
   ⟨3,[0,4,10]⟩,
   ⟨3,[0,1,2,3,5]⟩,
   ⟨2,[0,2,32]⟩,
   ⟨6,[0,1,49]⟩,
   ⟨3,[0,13]⟩,
   ⟨3,[0,1,88]⟩,
   ⟨3,[0,68]⟩,
   ⟨2,[0,6,12]⟩,
   ⟨6,[0,1,2,10]⟩,
   ⟨2,[0,1,50]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,1,90]⟩,
   ⟨2,[0,221]⟩,
   ⟨2,[0,3,9]⟩,
   ⟨2,[0,1,2,7]⟩,
   ⟨11,[0,1,3,6]⟩,
   ⟨2,[0,2,4,5]⟩,
   ⟨7,[0,226]⟩,
   ⟨5,[0,1,5,11]⟩,
   ⟨3,[0,41]⟩,
   ⟨5,[0,228]⟩,
   ⟨2,[0,128]⟩,
   ⟨5,[0,1]⟩,
   ⟨5,[0,3,4,7]⟩,
   ⟨2,[0,5,29]⟩,
   ⟨13,[0,1,12]⟩,
   ⟨2,[0,130]⟩,
   ⟨2,[0,232]⟩,
   ⟨3,[0,3,15]⟩,
   ⟨10,[0,1,2,4]⟩,
   ⟨17,[0,237]⟩,
   ⟨14,[0,1,2]⟩,
   ⟨2,[0,2,3,13]⟩,
   ⟨2,[0,1,95]⟩,
   ⟨5,[0,238]⟩,
   ⟨2,[0,1,4,8]⟩,
   ⟨11,[0,1,30]⟩,
   ⟨2,[0,1,3,20]⟩,
   ⟨2,[0,8,18]⟩,
   ⟨3,[0,43]⟩,
   ⟨6,[0,1,3,11]⟩,
   ⟨7,[0,244]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨3,[0,1,6,10]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done433 : Prefix digit 433 :=
  extend_run done385 tests433 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests481 : List Test :=
  [⟨7,[0,1,4]⟩,
   ⟨7,[0,1,2,15]⟩,
   ⟨11,[0,2,4,9]⟩,
   ⟨2,[0,250]⟩,
   ⟨5,[0,1,18]⟩,
   ⟨10,[0,2,3,8]⟩,
   ⟨6,[0,1,56]⟩,
   ⟨6,[0,2,5]⟩,
   ⟨2,[0,1,57]⟩,
   ⟨3,[0,4,11]⟩,
   ⟨3,[0,1,2,28]⟩,
   ⟨2,[0,6,24]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨2,[0,1,7,9]⟩,
   ⟨6,[0,1,3,21]⟩,
   ⟨2,[0,4,35]⟩,
   ⟨3,[0,5]⟩,
   ⟨3,[0,1,2,11]⟩,
   ⟨5,[0,1,101]⟩,
   ⟨2,[0,3,51]⟩,
   ⟨11,[0,8,20]⟩,
   ⟨5,[0,1,59]⟩,
   ⟨3,[0,3,4]⟩,
   ⟨3,[0,1,2,29]⟩,
   ⟨2,[0,146]⟩,
   ⟨5,[0,1,4,5]⟩,
   ⟨3,[0,82]⟩,
   ⟨7,[0,1]⟩,
   ⟨2,[0,2,39]⟩,
   ⟨3,[0,1,105]⟩,
   ⟨2,[0,268]⟩,
   ⟨2,[0,1,6]⟩,
   ⟨2,[0,2,69]⟩,
   ⟨2,[0,1,4,15]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨2,[0,1,61]⟩,
   ⟨17,[0,1,3]⟩,
   ⟨2,[0,152]⟩,
   ⟨2,[0,9,17]⟩,
   ⟨7,[0,1,2,16]⟩,
   ⟨3,[0,1,107]⟩,
   ⟨2,[0,1,2,3,6]⟩,
   ⟨2,[0,2,40]⟩,
   ⟨3,[0,1,45]⟩,
   ⟨3,[0,86]⟩,
   ⟨5,[0,1,109]⟩,
   ⟨2,[0,1,3,13]⟩,
   ⟨5,[0,278]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done481 : Prefix digit 481 :=
  extend_run done433 tests481 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests529 : List Test :=
  [⟨15,[0,1,2,4]⟩,
   ⟨2,[0,1,25]⟩,
   ⟨2,[0,1,110]⟩,
   ⟨2,[0,10,16]⟩,
   ⟨13,[0,2,72]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,156]⟩,
   ⟨2,[0,1,2,12]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨7,[0,4,5]⟩,
   ⟨2,[0,1,63]⟩,
   ⟨7,[0,1,3,23]⟩,
   ⟨3,[0,2,14]⟩,
   ⟨5,[0,3,56]⟩,
   ⟨2,[0,287]⟩,
   ⟨5,[0,1,21]⟩,
   ⟨2,[0,5,20]⟩,
   ⟨3,[0,2,42]⟩,
   ⟨3,[0,1,3,5]⟩,
   ⟨3,[0,91]⟩,
   ⟨5,[0,1,115]⟩,
   ⟨2,[0,2,3,4]⟩,
   ⟨2,[0,1,27]⟩,
   ⟨5,[0,291]⟩,
   ⟨2,[0,1,6,7]⟩,
   ⟨13,[0,2,24]⟩,
   ⟨11,[0,1]⟩,
   ⟨2,[0,1,3,10]⟩,
   ⟨13,[0,2,6,8]⟩,
   ⟨2,[0,4,23]⟩,
   ⟨3,[0,1,118]⟩,
   ⟨3,[0,93]⟩,
   ⟨2,[0,1,2,31]⟩,
   ⟨3,[0,1,20]⟩,
   ⟨2,[0,295]⟩,
   ⟨6,[0,1,120]⟩,
   ⟨3,[0,2]⟩,
   ⟨2,[0,1,8,9]⟩,
   ⟨5,[0,300]⟩,
   ⟨2,[0,6,16]⟩,
   ⟨2,[0,3,12]⟩,
   ⟨2,[0,1,2,18]⟩,
   ⟨3,[0,1,4,17]⟩,
   ⟨3,[0,4,8]⟩,
   ⟨10,[0,1,2]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨3,[0,96]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done529 : Prefix digit 529 :=
  extend_run done481 tests529 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests577 : List Test :=
  [⟨2,[0,1,4,10]⟩,
   ⟨2,[0,1,123]⟩,
   ⟨12,[0,1,2,32]⟩,
   ⟨5,[0,306]⟩,
   ⟨13,[0,1,13]⟩,
   ⟨2,[0,173]⟩,
   ⟨3,[0,1,3,4]⟩,
   ⟨5,[0,1,9]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨6,[0,2,81]⟩,
   ⟨3,[0,6,10]⟩,
   ⟨2,[0,1,7,11]⟩,
   ⟨2,[0,3,35]⟩,
   ⟨3,[0,1,2,14]⟩,
   ⟨2,[0,1,3,25]⟩,
   ⟨2,[0,178]⟩,
   ⟨2,[0,315]⟩,
   ⟨7,[0,2,3,17]⟩,
   ⟨5,[0,1,23]⟩,
   ⟨2,[0,318]⟩,
   ⟨3,[0,18]⟩,
   ⟨5,[0,1,40]⟩,
   ⟨3,[0,1,3,26]⟩,
   ⟨3,[0,57]⟩,
   ⟨2,[0,180]⟩,
   ⟨2,[0,1,128]⟩,
   ⟨2,[0,182]⟩,
   ⟨2,[0,3,36]⟩,
   ⟨3,[0,7,9]⟩,
   ⟨3,[0,2,5,6]⟩,
   ⟨3,[0,1,5,7]⟩,
   ⟨2,[0,2,23]⟩,
   ⟨3,[0,101]⟩,
   ⟨5,[0,8,24]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,187]⟩,
   ⟨2,[0,188]⟩,
   ⟨3,[0,1,53]⟩,
   ⟨2,[0,332]⟩,
   ⟨6,[0,1,74]⟩,
   ⟨11,[0,1,2,7]⟩,
   ⟨5,[0,9,21]⟩,
   ⟨11,[0,1,2,6]⟩,
   ⟨5,[0,1,75]⟩,
   ⟨2,[0,1,5,16]⟩,
   ⟨2,[0,1,2,3,4]⟩,
   ⟨2,[0,7,17]⟩,
   ⟨3,[0,1,2,10]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done577 : Prefix digit 577 :=
  extend_run done529 tests577 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests625 : List Test :=
  [⟨3,[0,20]⟩,
   ⟨11,[0,340]⟩,
   ⟨2,[0,2,3,18]⟩,
   ⟨5,[0,343]⟩,
   ⟨2,[0,1,137]⟩,
   ⟨5,[0,3,5]⟩,
   ⟨3,[0,1,5,17]⟩,
   ⟨6,[0,1,138]⟩,
   ⟨2,[0,350]⟩,
   ⟨7,[0,351]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨2,[0,1,78]⟩,
   ⟨3,[0,3,13]⟩,
   ⟨3,[0,1,2,3,8]⟩,
   ⟨11,[0,2,92]⟩,
   ⟨2,[0,8,15]⟩,
   ⟨3,[0,5,14]⟩,
   ⟨6,[0,1,79]⟩,
   ⟨6,[0,2,6,9]⟩,
   ⟨6,[0,1,2,4]⟩,
   ⟨5,[0,5,42]⟩,
   ⟨11,[0,1,8]⟩,
   ⟨2,[0,4,29]⟩,
   ⟨2,[0,1,58]⟩,
   ⟨3,[0,1,3,6]⟩,
   ⟨2,[0,12,17]⟩,
   ⟨3,[0,2,53]⟩,
   ⟨11,[0,4,49]⟩,
   ⟨2,[0,2,25]⟩,
   ⟨3,[0,2,30]⟩,
   ⟨5,[0,364]⟩,
   ⟨2,[0,365]⟩,
   ⟨6,[0,1,2,6]⟩,
   ⟨2,[0,1,8,11]⟩,
   ⟨19,[0,1,19]⟩,
   ⟨5,[0,3,8]⟩,
   ⟨6,[0,1,3,12]⟩,
   ⟨2,[0,2,4,14]⟩,
   ⟨2,[0,1,149]⟩,
   ⟨2,[0,210]⟩,
   ⟨7,[0,1,83]⟩,
   ⟨7,[0,2,98]⟩,
   ⟨2,[0,2,55]⟩,
   ⟨7,[0,1,2,4]⟩,
   ⟨3,[0,66]⟩,
   ⟨5,[0,4,52]⟩,
   ⟨2,[0,10,13]⟩,
   ⟨11,[0,2,27]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done625 : Prefix digit 625 :=
  extend_run done577 tests625 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests673 : List Test :=
  [⟨3,[0,2,56]⟩,
   ⟨3,[0,1,6,15]⟩,
   ⟨3,[0,122]⟩,
   ⟨3,[0,1,3,13]⟩,
   ⟨3,[0,1,2,41]⟩,
   ⟨3,[0,2,6]⟩,
   ⟨7,[0,1,48]⟩,
   ⟨7,[0,2,100]⟩,
   ⟨2,[0,11]⟩,
   ⟨3,[0,1,4,22]⟩,
   ⟨2,[0,391]⟩,
   ⟨2,[0,2,4]⟩,
   ⟨2,[0,393]⟩,
   ⟨2,[0,1,89]⟩,
   ⟨2,[0,1,26]⟩,
   ⟨2,[0,3,45]⟩,
   ⟨6,[0,1,2,10]⟩,
   ⟨5,[0,1,158]⟩,
   ⟨7,[0,401]⟩,
   ⟨3,[0,1,159]⟩,
   ⟨5,[0,1,36]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨3,[0,5,28]⟩,
   ⟨2,[0,1,160]⟩,
   ⟨11,[0,1,21]⟩,
   ⟨19,[0,2,104]⟩,
   ⟨5,[0,1,51]⟩,
   ⟨2,[0,2,3,12]⟩,
   ⟨2,[0,1,91]⟩,
   ⟨2,[0,1,27]⟩,
   ⟨6,[0,1,2,43]⟩,
   ⟨5,[0,409]⟩,
   ⟨2,[0,229]⟩,
   ⟨6,[0,1,2,24]⟩,
   ⟨2,[0,1,163]⟩,
   ⟨6,[0,1,3,33]⟩,
   ⟨2,[0,8,30]⟩,
   ⟨3,[0,6,13]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨2,[0,1,37]⟩,
   ⟨3,[0,4,18]⟩,
   ⟨5,[0,5,48]⟩,
   ⟨5,[0,416]⟩,
   ⟨7,[0,1,10]⟩,
   ⟨2,[0,12,20]⟩,
   ⟨3,[0,1,3,4,5]⟩,
   ⟨2,[0,4,32]⟩,
   ⟨5,[0,1,95]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done673 : Prefix digit 673 :=
  extend_run done625 tests673 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests721 : List Test :=
  [⟨5,[0,1,7,15]⟩,
   ⟨2,[0,6,23]⟩,
   ⟨17,[0,1,169]⟩,
   ⟨3,[0,134]⟩,
   ⟨7,[0,1,2,3,9]⟩,
   ⟨2,[0,2,111]⟩,
   ⟨5,[0,1,3,20]⟩,
   ⟨5,[0,11,22]⟩,
   ⟨3,[0,1,2,12]⟩,
   ⟨3,[0,1,5,21]⟩,
   ⟨2,[0,241]⟩,
   ⟨2,[0,3,85]⟩,
   ⟨2,[0,1,2,8]⟩,
   ⟨2,[0,245]⟩,
   ⟨11,[0,1,2,4,7]⟩,
   ⟨2,[0,1,98]⟩,
   ⟨7,[0,3,86]⟩,
   ⟨10,[0,1,2,3]⟩,
   ⟨7,[0,2,114]⟩,
   ⟨2,[0,247]⟩,
   ⟨2,[0,9,28]⟩,
   ⟨10,[0,1,4]⟩,
   ⟨2,[0,1,16]⟩,
   ⟨2,[0,249]⟩,
   ⟨2,[0,1,5,12]⟩,
   ⟨3,[0,139]⟩,
   ⟨6,[0,2,37]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨17,[0,2,31]⟩,
   ⟨10,[0,1,3,5]⟩,
   ⟨5,[0,6,43]⟩,
   ⟨14,[0,2,3,14]⟩,
   ⟨2,[0,1,184]⟩,
   ⟨2,[0,259]⟩,
   ⟨2,[0,449]⟩,
   ⟨7,[0,1,3,15]⟩,
   ⟨2,[0,1,2,47]⟩,
   ⟨2,[0,2,18]⟩,
   ⟨5,[0,1,186]⟩,
   ⟨2,[0,1,5,13]⟩,
   ⟨11,[0,453]⟩,
   ⟨2,[0,1,4,6]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨2,[0,455]⟩,
   ⟨2,[0,1,2,29]⟩,
   ⟨2,[0,7,40]⟩,
   ⟨3,[0,1,74]⟩,
   ⟨2,[0,1,103]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done721 : Prefix digit 721 :=
  extend_run done673 tests721 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests769 : List Test :=
  [⟨3,[0,3,17]⟩,
   ⟨22,[0,1,2,7]⟩,
   ⟨3,[0,147]⟩,
   ⟨2,[0,1,10,11]⟩,
   ⟨2,[0,459]⟩,
   ⟨2,[0,1,189]⟩,
   ⟨7,[0,2,124]⟩,
   ⟨13,[0,1,2,9]⟩,
   ⟨2,[0,2,6,12]⟩,
   ⟨5,[0,465]⟩,
   ⟨5,[0,1,4,15]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,271]⟩,
   ⟨3,[0,1,6,8]⟩,
   ⟨2,[0,3,95]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,1,7,10]⟩,
   ⟨7,[0,471]⟩,
   ⟨5,[0,15,18]⟩,
   ⟨5,[0,3,96]⟩,
   ⟨7,[0,2,4,5]⟩,
   ⟨3,[0,1,195]⟩,
   ⟨10,[0,1,5,8]⟩,
   ⟨3,[0,9,10]⟩,
   ⟨2,[0,2,3,26]⟩,
   ⟨5,[0,1,109]⟩,
   ⟨5,[0,480]⟩,
   ⟨2,[0,4,66]⟩,
   ⟨5,[0,1,7]⟩,
   ⟨6,[0,1,3,9]⟩,
   ⟨7,[0,1,2,17]⟩,
   ⟨6,[0,1,5,14]⟩,
   ⟨2,[0,4,38]⟩,
   ⟨7,[0,1,62]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨3,[0,157]⟩,
   ⟨2,[0,2,34]⟩,
   ⟨3,[0,50]⟩,
   ⟨2,[0,1,4,29]⟩,
   ⟨2,[0,1,3,23]⟩,
   ⟨2,[0,494]⟩,
   ⟨3,[0,159]⟩,
   ⟨2,[0,3,4]⟩,
   ⟨2,[0,1,6,11]⟩,
   ⟨13,[0,1,2,3]⟩,
   ⟨2,[0,3,57]⟩,
   ⟨2,[0,1,3,41]⟩,
   ⟨2,[0,1,2,30]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done769 : Prefix digit 769 :=
  extend_run done721 tests769 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests817 : List Test :=
  [⟨2,[0,499]⟩,
   ⟨3,[0,51]⟩,
   ⟨2,[0,1,19]⟩,
   ⟨6,[0,1,3,17]⟩,
   ⟨3,[0,1,207]⟩,
   ⟨5,[0,503]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨5,[0,505]⟩,
   ⟨2,[0,3,58]⟩,
   ⟨2,[0,1,4,16]⟩,
   ⟨3,[0,92]⟩,
   ⟨3,[0,164]⟩,
   ⟨5,[0,510]⟩,
   ⟨2,[0,7,26]⟩,
   ⟨3,[0,1,5,25]⟩,
   ⟨2,[0,3,102]⟩,
   ⟨2,[0,2,21]⟩,
   ⟨2,[0,1,120]⟩,
   ⟨3,[0,10]⟩,
   ⟨5,[0,1,216]⟩,
   ⟨3,[0,3,4,5]⟩,
   ⟨14,[0,1,2,23]⟩,
   ⟨11,[0,522]⟩,
   ⟨2,[0,1,4,17]⟩,
   ⟨2,[0,302]⟩,
   ⟨3,[0,2,25]⟩,
   ⟨5,[0,5,63]⟩,
   ⟨17,[0,1,67]⟩,
   ⟨2,[0,3,6]⟩,
   ⟨6,[0,1,2]⟩,
   ⟨11,[0,2,140]⟩,
   ⟨2,[0,304]⟩,
   ⟨2,[0,10,31]⟩,
   ⟨2,[0,528]⟩,
   ⟨7,[0,1,2,6]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨7,[0,1,7]⟩,
   ⟨2,[0,3,106]⟩,
   ⟨2,[0,1,2,32]⟩,
   ⟨2,[0,1,5,15]⟩,
   ⟨3,[0,4,14]⟩,
   ⟨6,[0,1,3,4]⟩,
   ⟨7,[0,1,68]⟩,
   ⟨3,[0,98]⟩,
   ⟨2,[0,3,108]⟩,
   ⟨3,[0,1,8,17]⟩,
   ⟨2,[0,3,13]⟩,
   ⟨2,[0,1,3,18]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done817 : Prefix digit 817 :=
  extend_run done769 tests817 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests865 : List Test :=
  [⟨5,[0,12,26]⟩,
   ⟨6,[0,1,2,14]⟩,
   ⟨2,[0,1,6,22]⟩,
   ⟨5,[0,3,7]⟩,
   ⟨13,[0,1,2,19]⟩,
   ⟨5,[0,1,3,9]⟩,
   ⟨5,[0,546]⟩,
   ⟨2,[0,1,223]⟩,
   ⟨2,[0,319]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨3,[0,1,225]⟩,
   ⟨6,[0,1,127]⟩,
   ⟨17,[0,1,2]⟩,
   ⟨3,[0,1,4,31]⟩,
   ⟨5,[0,17,19]⟩,
   ⟨2,[0,12,15]⟩,
   ⟨5,[0,1,228]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨3,[0,1,229]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨2,[0,1,37]⟩,
   ⟨7,[0,2,152]⟩,
   ⟨3,[0,1,93]⟩,
   ⟨2,[0,4,5,10]⟩,
   ⟨5,[0,1,5,7]⟩,
   ⟨11,[0,1,10]⟩,
   ⟨6,[0,1,2,34]⟩,
   ⟨13,[0,2,40]⟩,
   ⟨2,[0,563]⟩,
   ⟨3,[0,7,16]⟩,
   ⟨2,[0,1,2,5,8]⟩,
   ⟨7,[0,4,79]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨3,[0,1,7,21]⟩,
   ⟨2,[0,11,17]⟩,
   ⟨2,[0,3,117]⟩,
   ⟨3,[0,1,2,25]⟩,
   ⟨6,[0,1,11,12]⟩,
   ⟨10,[0,1,4,8]⟩,
   ⟨3,[0,1,5]⟩,
   ⟨3,[0,1,2,17]⟩,
   ⟨3,[0,2,49]⟩,
   ⟨2,[0,335]⟩,
   ⟨3,[0,1,240]⟩,
   ⟨3,[0,1,3,20]⟩,
   ⟨2,[0,2,88]⟩,
   ⟨2,[0,3,119]⟩,
   ⟨13,[0,1,2,3,4]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done865 : Prefix digit 865 :=
  extend_run done817 tests865 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests913 : List Test :=
  [⟨5,[0,1,136]⟩,
   ⟨3,[0,2,9]⟩,
   ⟨5,[0,1,76]⟩,
   ⟨3,[0,61]⟩,
   ⟨2,[0,1,9]⟩,
   ⟨2,[0,6,58]⟩,
   ⟨7,[0,2,8,12]⟩,
   ⟨2,[0,3,67]⟩,
   ⟨22,[0,1,4,5]⟩,
   ⟨3,[0,2,4,13]⟩,
   ⟨3,[0,1,7,22]⟩,
   ⟨3,[0,11]⟩,
   ⟨2,[0,2,5,20]⟩,
   ⟨3,[0,194]⟩,
   ⟨13,[0,1,2]⟩,
   ⟨2,[0,1,23]⟩,
   ⟨2,[0,1,3,49]⟩,
   ⟨3,[0,1,2,27]⟩,
   ⟨7,[0,1,18]⟩,
   ⟨3,[0,1,253]⟩,
   ⟨3,[0,3,39]⟩,
   ⟨7,[0,1,2]⟩,
   ⟨3,[0,1,99]⟩,
   ⟨5,[0,591]⟩,
   ⟨6,[0,1,2,37]⟩,
   ⟨2,[0,2,44]⟩,
   ⟨5,[0,3,4]⟩,
   ⟨2,[0,1,10,15]⟩,
   ⟨3,[0,1,2,3,14]⟩,
   ⟨2,[0,1,17]⟩,
   ⟨2,[0,1,2,4]⟩,
   ⟨2,[0,4,12]⟩,
   ⟨2,[0,2,3,19]⟩,
   ⟨2,[0,1,144]⟩,
   ⟨2,[0,5,43]⟩,
   ⟨5,[0,605]⟩,
   ⟨2,[0,1,2,5]⟩,
   ⟨7,[0,1,15]⟩,
   ⟨6,[0,2,171]⟩,
   ⟨5,[0,7,56]⟩,
   ⟨7,[0,1,103]⟩,
   ⟨7,[0,2,5,21]⟩,
   ⟨2,[0,2,26]⟩,
   ⟨3,[0,1,6,25]⟩,
   ⟨7,[0,1,2,13]⟩,
   ⟨3,[0,6,7]⟩,
   ⟨2,[0,1,149]⟩,
   ⟨19,[0,2,174]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done913 : Prefix digit 913 :=
  extend_run done865 tests913 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests961 : List Test :=
  [⟨2,[0,5,78]⟩,
   ⟨7,[0,1,4,21]⟩,
   ⟨3,[0,37]⟩,
   ⟨5,[0,1,5,18]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨2,[0,375]⟩,
   ⟨5,[0,1,152]⟩,
   ⟨2,[0,3,74]⟩,
   ⟨5,[0,1,3,4,8]⟩,
   ⟨6,[0,1,44]⟩,
   ⟨7,[0,1,11]⟩,
   ⟨5,[0,1,5,32]⟩,
   ⟨2,[0,380]⟩,
   ⟨11,[0,1,3]⟩,
   ⟨2,[0,1,9,10]⟩,
   ⟨7,[0,1,2,7]⟩,
   ⟨2,[0,1,3,13]⟩,
   ⟨5,[0,4,6,9]⟩,
   ⟨3,[0,217]⟩,
   ⟨7,[0,1,49]⟩,
   ⟨5,[0,8,52]⟩,
   ⟨2,[0,14,16]⟩,
   ⟨3,[0,3,77]⟩,
   ⟨3,[0,1,6,28]⟩,
   ⟨5,[0,3,4,20]⟩,
   ⟨13,[0,1,2]⟩,
   ⟨3,[0,221]⟩,
   ⟨7,[0,643]⟩,
   ⟨3,[0,1,4,7]⟩,
   ⟨3,[0,1,2,5,9]⟩,
   ⟨2,[0,1,8,12]⟩,
   ⟨3,[0,3,9]⟩,
   ⟨7,[0,2,3,37]⟩,
   ⟨5,[0,16,24]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨2,[0,652]⟩,
   ⟨3,[0,71]⟩,
   ⟨7,[0,1,2,3,4]⟩,
   ⟨3,[0,128]⟩,
   ⟨2,[0,662]⟩,
   ⟨6,[0,1,2,5]⟩,
   ⟨2,[0,9,25]⟩,
   ⟨3,[0,1,7,26]⟩,
   ⟨5,[0,13,32]⟩,
   ⟨3,[0,2,16]⟩,
   ⟨5,[0,666]⟩,
   ⟨2,[0,414]⟩,
   ⟨5,[0,18,23]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done961 : Prefix digit 961 :=
  extend_run done913 tests961 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1009 : List Test :=
  [⟨2,[0,7,36]⟩,
   ⟨2,[0,14,30]⟩,
   ⟨3,[0,1,297]⟩,
   ⟨10,[0,1,2,3,7]⟩,
   ⟨13,[0,1,8,9]⟩,
   ⟨2,[0,1,47]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨3,[0,133]⟩,
   ⟨7,[0,20,22]⟩,
   ⟨2,[0,2,3]⟩,
   ⟨2,[0,1,306]⟩,
   ⟨7,[0,1,4,14]⟩,
   ⟨14,[0,1,2,4,7]⟩,
   ⟨2,[0,1,175]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨2,[0,1,176]⟩,
   ⟨3,[0,3,48]⟩,
   ⟨13,[0,1,2,15]⟩,
   ⟨2,[0,1,4,43]⟩,
   ⟨7,[0,2,206]⟩,
   ⟨3,[0,250]⟩,
   ⟨2,[0,2,115]⟩,
   ⟨2,[0,3,5,19]⟩,
   ⟨7,[0,4,7,10]⟩,
   ⟨3,[0,2,5]⟩,
   ⟨2,[0,699]⟩,
   ⟨2,[0,704]⟩,
   ⟨2,[0,446]⟩,
   ⟨3,[0,1,4,18]⟩,
   ⟨3,[0,5]⟩,
   ⟨2,[0,1,5,7]⟩,
   ⟨10,[0,1,2,47]⟩,
   ⟨3,[0,1,3,4,9]⟩,
   ⟨5,[0,1,5,13]⟩,
   ⟨10,[0,2,4,17]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨3,[0,9]⟩,
   ⟨2,[0,715]⟩,
   ⟨3,[0,263]⟩,
   ⟨6,[0,1,6,18]⟩,
   ⟨2,[0,2,11]⟩,
   ⟨3,[0,27]⟩,
   ⟨2,[0,1,334]⟩,
   ⟨23,[0,1,4,5]⟩,
   ⟨2,[0,3,165]⟩,
   ⟨7,[0,725]⟩,
   ⟨2,[0,460]⟩,
   ⟨2,[0,5,12]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1009 : Prefix digit 1009 :=
  extend_run done961 tests1009 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1057 : List Test :=
  [⟨3,[0,1,3,66]⟩,
   ⟨3,[0,11,14]⟩,
   ⟨2,[0,466]⟩,
   ⟨3,[0,1,339]⟩,
   ⟨2,[0,1,2,90]⟩,
   ⟨6,[0,1,3,38]⟩,
   ⟨2,[0,2,59]⟩,
   ⟨7,[0,1,2,3,18]⟩,
   ⟨3,[0,2,4]⟩,
   ⟨5,[0,735]⟩,
   ⟨6,[0,1,31]⟩,
   ⟨3,[0,9,17]⟩,
   ⟨13,[0,738]⟩,
   ⟨2,[0,1,193]⟩,
   ⟨5,[0,739]⟩,
   ⟨19,[0,1,2,3,6]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨19,[0,1,3]⟩,
   ⟨3,[0,1,7,30]⟩,
   ⟨2,[0,1,3,39]⟩,
   ⟨5,[0,1,7]⟩,
   ⟨2,[0,2,6,13]⟩,
   ⟨3,[0,88]⟩,
   ⟨3,[0,1,141]⟩,
   ⟨2,[0,1,2,5,7]⟩,
   ⟨2,[0,1,3,70]⟩,
   ⟨2,[0,756]⟩,
   ⟨2,[0,2,235]⟩,
   ⟨2,[0,3,4,24]⟩,
   ⟨2,[0,15,19]⟩,
   ⟨5,[0,1,36]⟩,
   ⟨3,[0,2,74]⟩,
   ⟨2,[0,497]⟩,
   ⟨2,[0,1,362]⟩,
   ⟨2,[0,4,68]⟩,
   ⟨5,[0,769]⟩,
   ⟨2,[0,770]⟩,
   ⟨6,[0,2,3,4]⟩,
   ⟨2,[0,504]⟩,
   ⟨5,[0,1,209]⟩,
   ⟨3,[0,5,34]⟩,
   ⟨3,[0,3,33]⟩,
   ⟨23,[0,1,2,5]⟩,
   ⟨3,[0,1,6]⟩,
   ⟨2,[0,509]⟩,
   ⟨5,[0,1,4,21]⟩,
   ⟨2,[0,1,2,9]⟩,
   ⟨2,[0,2,4,5]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1057 : Prefix digit 1057 :=
  extend_run done1009 tests1057 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1105 : List Test :=
  [⟨2,[0,1,13,17]⟩,
   ⟨5,[0,784]⟩,
   ⟨2,[0,515]⟩,
   ⟨2,[0,4,71]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨3,[0,2,77]⟩,
   ⟨5,[0,1,5,6]⟩,
   ⟨2,[0,9,58]⟩,
   ⟨6,[0,2,252]⟩,
   ⟨7,[0,1,2,40]⟩,
   ⟨2,[0,527]⟩,
   ⟨2,[0,1,3,76]⟩,
   ⟨7,[0,1,4,10]⟩,
   ⟨2,[0,1,2,3,5]⟩,
   ⟨10,[0,1,7]⟩,
   ⟨3,[0,1,391]⟩,
   ⟨6,[0,2,26]⟩,
   ⟨2,[0,3,7,10]⟩,
   ⟨2,[0,809]⟩,
   ⟨3,[0,1,4,53]⟩,
   ⟨10,[0,2,3,6]⟩,
   ⟨3,[0,97]⟩,
   ⟨2,[0,1,5,27]⟩,
   ⟨3,[0,1,4,8]⟩,
   ⟨5,[0,3,195]⟩,
   ⟨3,[0,1,3,7]⟩,
   ⟨7,[0,2,12]⟩,
   ⟨17,[0,1,2,14]⟩,
   ⟨2,[0,2,262]⟩,
   ⟨2,[0,5,118]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨2,[0,547]⟩,
   ⟨2,[0,22,26]⟩,
   ⟨2,[0,3,199]⟩,
   ⟨2,[0,550]⟩,
   ⟨7,[0,1,4,31]⟩,
   ⟨2,[0,1,10]⟩,
   ⟨3,[0,2,83]⟩,
   ⟨5,[0,831]⟩,
   ⟨11,[0,2,68]⟩,
   ⟨14,[0,1,128]⟩,
   ⟨3,[0,182]⟩,
   ⟨5,[0,1]⟩,
   ⟨10,[0,1,2,61]⟩,
   ⟨3,[0,1,5,48]⟩,
   ⟨3,[0,1,2,107]⟩,
   ⟨2,[0,1,418]⟩,
   ⟨6,[0,1,166]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1105 : Prefix digit 1105 :=
  extend_run done1057 tests1105 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1153 : List Test :=
  [⟨3,[0,1,2,45]⟩,
   ⟨2,[0,566]⟩,
   ⟨7,[0,2,3,11]⟩,
   ⟨7,[0,1,4,8]⟩,
   ⟨3,[0,1,424]⟩,
   ⟨2,[0,1,3,10]⟩,
   ⟨3,[0,13,15]⟩,
   ⟨2,[0,2,20]⟩,
   ⟨2,[0,1,11,22]⟩,
   ⟨3,[0,1,3,84]⟩,
   ⟨13,[0,1,2,3,4]⟩,
   ⟨3,[0,2,89]⟩,
   ⟨3,[0,1,3]⟩,
   ⟨6,[0,5,8,10]⟩,
   ⟨3,[0,5,40]⟩,
   ⟨10,[0,1,2,63]⟩,
   ⟨2,[0,2,4,6]⟩,
   ⟨3,[0,340]⟩,
   ⟨2,[0,13,28]⟩,
   ⟨2,[0,1,97]⟩,
   ⟨5,[0,1,9]⟩,
   ⟨5,[0,3,6,21]⟩,
   ⟨2,[0,876]⟩,
   ⟨2,[0,1,432]⟩,
   ⟨2,[0,1,3,48]⟩,
   ⟨19,[0,1,434]⟩,
   ⟨6,[0,2,51]⟩,
   ⟨2,[0,2,3,32]⟩,
   ⟨3,[0,1,8,33]⟩,
   ⟨2,[0,1,40]⟩,
   ⟨2,[0,885]⟩,
   ⟨2,[0,1,71]⟩,
   ⟨3,[0,1,5,22]⟩,
   ⟨3,[0,3,68]⟩,
   ⟨13,[0,1,2]⟩,
   ⟨3,[0,7]⟩,
   ⟨6,[0,1,99]⟩,
   ⟨13,[0,1,2,3,10]⟩,
   ⟨2,[0,2,164]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨7,[0,1,3,18]⟩,
   ⟨13,[0,1,2,4]⟩,
   ⟨2,[0,1,5,30]⟩,
   ⟨3,[0,2,10]⟩,
   ⟨3,[0,4,29]⟩,
   ⟨7,[0,8,83]⟩,
   ⟨6,[0,1,12]⟩,
   ⟨3,[0,3,23]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1153 : Prefix digit 1153 :=
  extend_run done1105 tests1153 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1201 : List Test :=
  [⟨11,[0,2,299]⟩,
   ⟨10,[0,1,3,6]⟩,
   ⟨3,[0,2,3,4,5]⟩,
   ⟨5,[0,3,225]⟩,
   ⟨7,[0,1,10]⟩,
   ⟨6,[0,1,2,18]⟩,
   ⟨10,[0,1,80]⟩,
   ⟨2,[0,14,27]⟩,
   ⟨2,[0,1,8,20]⟩,
   ⟨13,[0,1,2,3]⟩,
   ⟨2,[0,2,169]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨2,[0,3,128]⟩,
   ⟨3,[0,365]⟩,
   ⟨6,[0,2,5,36]⟩,
   ⟨3,[0,1,2,48]⟩,
   ⟨2,[0,1,265]⟩,
   ⟨5,[0,906]⟩,
   ⟨5,[0,1,4,5]⟩,
   ⟨7,[0,1,2,13]⟩,
   ⟨5,[0,1,3,6,9]⟩,
   ⟨2,[0,615]⟩,
   ⟨3,[0,1,189]⟩,
   ⟨2,[0,617]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨10,[0,1,4,21]⟩,
   ⟨5,[0,3,236]⟩,
   ⟨7,[0,1,28]⟩,
   ⟨2,[0,14,47]⟩,
   ⟨2,[0,2,4,42]⟩,
   ⟨2,[0,1,10,29]⟩,
   ⟨19,[0,1,2,4]⟩,
   ⟨3,[0,6,63]⟩,
   ⟨13,[0,1,3]⟩,
   ⟨2,[0,918]⟩,
   ⟨2,[0,2,177]⟩,
   ⟨2,[0,920]⟩,
   ⟨3,[0,38]⟩,
   ⟨5,[0,3,4,33]⟩,
   ⟨2,[0,2,3,62]⟩,
   ⟨2,[0,1,45]⟩,
   ⟨5,[0,5,143]⟩,
   ⟨2,[0,1,6,46]⟩,
   ⟨5,[0,1,9,10]⟩,
   ⟨2,[0,2,321]⟩,
   ⟨2,[0,1,2,7]⟩,
   ⟨10,[0,1,3,13]⟩,
   ⟨6,[0,4,5,7]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1201 : Prefix digit 1201 :=
  extend_run done1153 tests1201 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1249 : List Test :=
  [⟨3,[0,1,2,9]⟩,
   ⟨11,[0,1,2,3,5]⟩,
   ⟨2,[0,1,483]⟩,
   ⟨2,[0,5,81]⟩,
   ⟨5,[0,1,8,15]⟩,
   ⟨3,[0,1,2,129]⟩,
   ⟨2,[0,1,7,43]⟩,
   ⟨2,[0,3,137]⟩,
   ⟨3,[0,10,23]⟩,
   ⟨2,[0,2,14]⟩,
   ⟨2,[0,4,95]⟩,
   ⟨2,[0,1,2,130]⟩,
   ⟨3,[0,7,20]⟩,
   ⟨2,[0,638]⟩,
   ⟨6,[0,1,3,16]⟩,
   ⟨5,[0,15,46]⟩,
   ⟨2,[0,1,2]⟩,
   ⟨3,[0,1,5,6]⟩,
   ⟨2,[0,1,2,5,9]⟩,
   ⟨2,[0,1,2,30]⟩,
   ⟨3,[0,14,17]⟩,
   ⟨5,[0,1,3,7,9]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨2,[0,4,6,10]⟩,
   ⟨3,[0,1,3,21]⟩,
   ⟨3,[0,1,2,3,11]⟩,
   ⟨3,[0,2,4,15]⟩,
   ⟨2,[0,3,260]⟩,
   ⟨3,[0,1,2,4,19]⟩,
   ⟨5,[0,1,37]⟩,
   ⟨5,[0,1,4,23]⟩,
   ⟨2,[0,1,3,4,6]⟩,
   ⟨2,[0,959]⟩,
   ⟨2,[0,1,4,40]⟩,
   ⟨2,[0,17,24]⟩,
   ⟨5,[0,1,295]⟩,
   ⟨3,[0,1,214]⟩,
   ⟨2,[0,7,64]⟩,
   ⟨2,[0,1,4,7]⟩,
   ⟨2,[0,1,3,103]⟩,
   ⟨2,[0,1,297]⟩,
   ⟨7,[0,1,167]⟩,
   ⟨2,[0,15,29]⟩,
   ⟨2,[0,5,89]⟩,
   ⟨2,[0,1,3,12]⟩,
   ⟨6,[0,1,2,3,8]⟩,
   ⟨17,[0,1,2,5,10]⟩,
   ⟨2,[0,967]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1249 : Prefix digit 1249 :=
  extend_run done1201 tests1249 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1297 : List Test :=
  [⟨3,[0,1,86]⟩,
   ⟨5,[0,1,5]⟩,
   ⟨2,[0,1,6,51]⟩,
   ⟨6,[0,1,528]⟩,
   ⟨7,[0,1,2,3,5]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨2,[0,8,56]⟩,
   ⟨2,[0,1,2,3,16]⟩,
   ⟨2,[0,2,6,20]⟩,
   ⟨2,[0,2,3,19]⟩,
   ⟨3,[0,3,47]⟩,
   ⟨2,[0,4,103]⟩,
   ⟨5,[0,1,9]⟩,
   ⟨3,[0,245]⟩,
   ⟨5,[0,1,3,5,8]⟩,
   ⟨3,[0,4,5]⟩,
   ⟨3,[0,1,2,145]⟩,
   ⟨2,[0,3,6,15]⟩,
   ⟨3,[0,2,4,8]⟩,
   ⟨7,[0,1,4,24]⟩,
   ⟨2,[0,982]⟩,
   ⟨2,[0,1,318]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨2,[0,1,2,148]⟩,
   ⟨3,[0,5,10]⟩,
   ⟨7,[0,1,71]⟩,
   ⟨5,[0,1,57]⟩,
   ⟨13,[0,1,2,3,10]⟩,
   ⟨7,[0,1,3,8]⟩,
   ⟨2,[0,1,7,49]⟩,
   ⟨3,[0,1,228]⟩,
   ⟨2,[0,2,372]⟩,
   ⟨6,[0,1,3,64]⟩,
   ⟨3,[0,1,2,61]⟩,
   ⟨3,[0,5,30]⟩,
   ⟨5,[0,4,197]⟩,
   ⟨22,[0,1,2,23]⟩,
   ⟨5,[0,3,290]⟩,
   ⟨2,[0,711]⟩,
   ⟨5,[0,1,5,13]⟩,
   ⟨13,[0,23,35]⟩,
   ⟨11,[0,1,2,3]⟩,
   ⟨7,[0,2,3,4]⟩,
   ⟨6,[0,1,564]⟩,
   ⟨2,[0,26,31]⟩,
   ⟨2,[0,27,30]⟩,
   ⟨6,[0,1,2,25]⟩,
   ⟨5,[0,1,567]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1297 : Prefix digit 1297 :=
  extend_run done1249 tests1297 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1345 : List Test :=
  [⟨5,[0,1,6,18]⟩,
   ⟨2,[0,1,134]⟩,
   ⟨17,[0,2,5,46]⟩,
   ⟨7,[0,1,2,49]⟩,
   ⟨2,[0,3,59]⟩,
   ⟨7,[0,1,12,29]⟩,
   ⟨3,[0,1,242]⟩,
   ⟨3,[0,1,4,14]⟩,
   ⟨5,[0,1,339]⟩,
   ⟨3,[0,2,3]⟩,
   ⟨2,[0,1,39]⟩,
   ⟨2,[0,1,2,4,6]⟩,
   ⟨5,[0,1,3,38]⟩,
   ⟨2,[0,1017]⟩,
   ⟨3,[0,1,580]⟩,
   ⟨3,[0,1,246]⟩,
   ⟨6,[0,1,2,3]⟩,
   ⟨3,[0,1,4,82]⟩,
   ⟨5,[0,1,9,12]⟩,
   ⟨2,[0,2,223]⟩,
   ⟨2,[0,1,347]⟩,
   ⟨5,[0,1,45]⟩,
   ⟨2,[0,2,225]⟩,
   ⟨22,[0,1,3,7]⟩,
   ⟨14,[0,2,8]⟩,
   ⟨3,[0,16,17]⟩,
   ⟨10,[0,4,215]⟩,
   ⟨2,[0,1,354]⟩,
   ⟨2,[0,1,2,163]⟩,
   ⟨13,[0,1,255]⟩,
   ⟨7,[0,1,2,3,33]⟩,
   ⟨3,[0,2,20]⟩,
   ⟨5,[0,6,148]⟩,
   ⟨3,[0,280]⟩,
   ⟨2,[0,752]⟩,
   ⟨3,[0,1,18,20]⟩,
   ⟨2,[0,1,4,47]⟩,
   ⟨2,[0,11,45]⟩,
   ⟨3,[0,1,3,7,11]⟩,
   ⟨2,[0,1,595]⟩,
   ⟨3,[0,1,2,3,14]⟩,
   ⟨7,[0,1,597]⟩,
   ⟨2,[0,759]⟩,
   ⟨10,[0,1,3,21]⟩,
   ⟨21,[0,1,2,6,16]⟩,
   ⟨3,[0,1,9,39]⟩,
   ⟨5,[0,1,5,13]⟩,
   ⟨2,[0,2,11,12]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1345 : Prefix digit 1345 :=
  extend_run done1297 tests1345 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1393 : List Test :=
  [⟨2,[0,9,55]⟩,
   ⟨2,[0,1043]⟩,
   ⟨7,[0,1,4,89]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨3,[0,1,2,171]⟩,
   ⟨7,[0,1,205]⟩,
   ⟨5,[0,1,27]⟩,
   ⟨7,[0,1,2,54]⟩,
   ⟨17,[0,2,4,59]⟩,
   ⟨15,[0,1,208]⟩,
   ⟨2,[0,2,7,37]⟩,
   ⟨3,[0,1,3,5,7]⟩,
   ⟨10,[0,1,4,16]⟩,
   ⟨7,[0,1,83]⟩,
   ⟨5,[0,3,101]⟩,
   ⟨6,[0,1,2,68]⟩,
   ⟨31,[0,2,13,20]⟩,
   ⟨6,[0,2,137]⟩,
   ⟨2,[0,1059]⟩,
   ⟨3,[0,1,3,53]⟩,
   ⟨3,[0,1,6,63]⟩,
   ⟨3,[0,12,24]⟩,
   ⟨2,[0,1,3,134]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨13,[0,1,3,42]⟩,
   ⟨2,[0,4,230]⟩,
   ⟨5,[0,1,3,75]⟩,
   ⟨15,[0,1,3]⟩,
   ⟨5,[0,3,337]⟩,
   ⟨2,[0,2,3,89]⟩,
   ⟨5,[0,1,11,20]⟩,
   ⟨3,[0,2,140]⟩,
   ⟨2,[0,1,389]⟩,
   ⟨2,[0,3,192]⟩,
   ⟨13,[0,2,3,18]⟩,
   ⟨3,[0,5,65]⟩,
   ⟨2,[0,1,2,12]⟩,
   ⟨2,[0,1078]⟩,
   ⟨7,[0,5,207]⟩,
   ⟨6,[0,1,2,3,15]⟩,
   ⟨2,[0,1,396]⟩,
   ⟨6,[0,1,641]⟩,
   ⟨3,[0,175]⟩,
   ⟨2,[0,1,642]⟩,
   ⟨11,[0,1,3,18]⟩,
   ⟨2,[0,816]⟩,
   ⟨3,[0,3,6,19]⟩,
   ⟨5,[0,1085]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1393 : Prefix digit 1393 :=
  extend_run done1345 tests1393 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1441 : List Test :=
  [⟨2,[0,1,4,14]⟩,
   ⟨3,[0,1,46]⟩,
   ⟨2,[0,1,403]⟩,
   ⟨2,[0,824]⟩,
   ⟨2,[0,1,650]⟩,
   ⟨5,[0,1,3,6]⟩,
   ⟨3,[0,16,20]⟩,
   ⟨7,[0,2,3,6,9]⟩,
   ⟨2,[0,830]⟩,
   ⟨2,[0,1,2,3,4]⟩,
   ⟨7,[0,3,360]⟩,
   ⟨7,[0,1,4]⟩,
   ⟨2,[0,835]⟩,
   ⟨2,[0,27,37]⟩,
   ⟨2,[0,3,8,28]⟩,
   ⟨2,[0,2,468]⟩,
   ⟨11,[0,1,2,4,27]⟩,
   ⟨5,[0,1,93]⟩,
   ⟨5,[0,5,217]⟩,
   ⟨17,[0,2,473]⟩,
   ⟨11,[0,2,476]⟩,
   ⟨2,[0,1,2,51]⟩,
   ⟨3,[0,1,13,33]⟩,
   ⟨12,[0,1,2,3,7]⟩,
   ⟨3,[0,4,79]⟩,
   ⟨2,[0,1,3,4,5]⟩,
   ⟨2,[0,1,2,109]⟩,
   ⟨5,[0,1,14]⟩,
   ⟨2,[0,1,6,16]⟩,
   ⟨3,[0,19]⟩,
   ⟨3,[0,4,143]⟩,
   ⟨5,[0,1,4,8]⟩,
   ⟨2,[0,1,304]⟩,
   ⟨3,[0,5,70]⟩,
   ⟨3,[0,13,27]⟩,
   ⟨3,[0,189]⟩,
   ⟨2,[0,1,3,84]⟩,
   ⟨2,[0,1,427]⟩,
   ⟨13,[0,1,6,8]⟩,
   ⟨2,[0,1,3,34]⟩,
   ⟨3,[0,1,310]⟩,
   ⟨2,[0,2,5,6]⟩,
   ⟨3,[0,1,688]⟩,
   ⟨3,[0,1,50]⟩,
   ⟨3,[0,7,53]⟩,
   ⟨2,[0,1,177]⟩,
   ⟨13,[0,1,695]⟩,
   ⟨2,[0,880]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1441 : Prefix digit 1441 :=
  extend_run done1393 tests1441 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1489 : List Test :=
  [⟨13,[0,1,2,115]⟩,
   ⟨3,[0,1,2,4,5]⟩,
   ⟨2,[0,2,136]⟩,
   ⟨2,[0,1,438]⟩,
   ⟨5,[0,1,4,61]⟩,
   ⟨5,[0,1,56]⟩,
   ⟨2,[0,1,439]⟩,
   ⟨5,[0,1,9,47]⟩,
   ⟨3,[0,2,4,23]⟩,
   ⟨2,[0,4,274]⟩,
   ⟨2,[0,4,7,14]⟩,
   ⟨7,[0,2,3,29]⟩,
   ⟨7,[0,1150]⟩,
   ⟨5,[0,1,9,49]⟩,
   ⟨3,[0,1,2,3,42]⟩,
   ⟨2,[0,1,131]⟩,
   ⟨11,[0,2,4,20]⟩,
   ⟨5,[0,1,3,51]⟩,
   ⟨10,[0,1,10]⟩,
   ⟨5,[0,8,150]⟩,
   ⟨2,[0,1,6,45]⟩,
   ⟨2,[0,1166]⟩,
   ⟨6,[0,1,133]⟩,
   ⟨5,[0,1,265]⟩,
   ⟨5,[0,1,13,15]⟩,
   ⟨5,[0,1,722]⟩,
   ⟨17,[0,1,2,13]⟩,
   ⟨7,[0,3,415]⟩,
   ⟨2,[0,13,52]⟩,
   ⟨3,[0,616]⟩,
   ⟨5,[0,1,6]⟩,
   ⟨2,[0,4,160]⟩,
   ⟨3,[0,37]⟩,
   ⟨2,[0,2,536]⟩,
   ⟨3,[0,1,5,40]⟩,
   ⟨5,[0,1,3]⟩,
   ⟨5,[0,6,203]⟩,
   ⟨2,[0,921]⟩,
   ⟨2,[0,922]⟩,
   ⟨7,[0,1,153]⟩,
   ⟨19,[0,5,10,15]⟩,
   ⟨7,[0,3,13,19]⟩,
   ⟨2,[0,23,52]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨2,[0,4,294]⟩,
   ⟨3,[0,380]⟩,
   ⟨3,[0,1,3,4,10]⟩,
   ⟨2,[0,12,55]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1489 : Prefix digit 1489 :=
  extend_run done1441 tests1489 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1537 : List Test :=
  [⟨2,[0,2,3,113]⟩,
   ⟨2,[0,3,5,51]⟩,
   ⟨3,[0,1,12,16]⟩,
   ⟨11,[0,1,2,229]⟩,
   ⟨3,[0,4,10]⟩,
   ⟨2,[0,1,2,24]⟩,
   ⟨6,[0,2,6,54]⟩,
   ⟨3,[0,1,4,5,6]⟩,
   ⟨2,[0,932]⟩,
   ⟨2,[0,1211]⟩,
   ⟨2,[0,1,488]⟩,
   ⟨2,[0,1,2,6,9]⟩,
   ⟨13,[0,1,89]⟩,
   ⟨2,[0,2,8,24]⟩,
   ⟨5,[0,1,11,18]⟩,
   ⟨5,[0,1,284]⟩,
   ⟨3,[0,1,5,105]⟩,
   ⟨3,[0,1,3,5,22]⟩,
   ⟨10,[0,1,2,4,8]⟩,
   ⟨3,[0,3,256]⟩,
   ⟨10,[0,1,3,6]⟩,
   ⟨3,[0,226]⟩,
   ⟨2,[0,1,5,44]⟩,
   ⟨10,[0,3,11,23]⟩,
   ⟨2,[0,3,5,30]⟩,
   ⟨3,[0,1,2,3,5,6]⟩,
   ⟨2,[0,18,68]⟩,
   ⟨5,[0,3,448]⟩,
   ⟨3,[0,2,50]⟩,
   ⟨6,[0,4,5,37]⟩,
   ⟨2,[0,1227]⟩,
   ⟨15,[0,3,6]⟩,
   ⟨17,[0,1228]⟩,
   ⟨5,[0,7,200]⟩,
   ⟨11,[0,2,4,6]⟩,
   ⟨6,[0,1,2,4,19]⟩,
   ⟨7,[0,3,4,62]⟩,
   ⟨2,[0,1,3,188]⟩,
   ⟨17,[0,1,166]⟩,
   ⟨3,[0,1,786]⟩,
   ⟨13,[0,1,4,7]⟩,
   ⟨3,[0,3,8,11]⟩,
   ⟨2,[0,21,35]⟩,
   ⟨5,[0,1,5,6]⟩,
   ⟨7,[0,1,2,16]⟩,
   ⟨7,[0,1,167]⟩,
   ⟨17,[0,1,3,4,5]⟩,
   ⟨6,[0,2,588]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1537 : Prefix digit 1537 :=
  extend_run done1489 tests1537 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1585 : List Test :=
  [⟨6,[0,5,6,28]⟩,
   ⟨5,[0,1248]⟩,
   ⟨2,[0,2,356]⟩,
   ⟨3,[0,1,3,191]⟩,
   ⟨34,[0,1,3,24]⟩,
   ⟨7,[0,1,2,12]⟩,
   ⟨2,[0,1,2,17]⟩,
   ⟨10,[0,2,8,13]⟩,
   ⟨2,[0,1255]⟩,
   ⟨3,[0,1,10,23]⟩,
   ⟨2,[0,1,5,19]⟩,
   ⟨7,[0,2,601]⟩,
   ⟨2,[0,2,3,4,5]⟩,
   ⟨2,[0,1262]⟩,
   ⟨5,[0,5,291]⟩,
   ⟨3,[0,2,3,71]⟩,
   ⟨3,[0,246]⟩,
   ⟨3,[0,1,2,5,13]⟩,
   ⟨2,[0,1,2,145]⟩,
   ⟨5,[0,6,233]⟩,
   ⟨7,[0,1,2,9]⟩,
   ⟨3,[0,3,4,12]⟩,
   ⟨3,[0,1,64]⟩,
   ⟨2,[0,3,480]⟩,
   ⟨19,[0,1,5,37]⟩,
   ⟨2,[0,1,3,110]⟩,
   ⟨3,[0,1,2,3]⟩,
   ⟨3,[0,1,2,4,10]⟩,
   ⟨5,[0,1269]⟩,
   ⟨3,[0,1,825]⟩,
   ⟨17,[0,1,2,4,5]⟩,
   ⟨2,[0,8,187]⟩,
   ⟨11,[0,1,9,34]⟩,
   ⟨7,[0,1,2,268]⟩,
   ⟨17,[0,1,2,3,10]⟩,
   ⟨5,[0,28,51]⟩,
   ⟨2,[0,1,408]⟩,
   ⟨3,[0,9,29]⟩,
   ⟨2,[0,2,3,132]⟩,
   ⟨3,[0,1,16,34]⟩,
   ⟨2,[0,1,2,152]⟩,
   ⟨2,[0,989]⟩,
   ⟨18,[0,1,3,46]⟩,
   ⟨7,[0,1,8,43]⟩,
   ⟨2,[0,1,3,14]⟩,
   ⟨7,[0,1,2,23]⟩,
   ⟨3,[0,2,4,17]⟩,
   ⟨2,[0,5,173]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1585 : Prefix digit 1585 :=
  extend_run done1537 tests1585 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1633 : List Test :=
  [⟨3,[0,1,3,207]⟩,
   ⟨3,[0,6,77]⟩,
   ⟨7,[0,1,2,35]⟩,
   ⟨7,[0,1,330]⟩,
   ⟨22,[0,1,2,3,5]⟩,
   ⟨5,[0,33,44]⟩,
   ⟨5,[0,1,426]⟩,
   ⟨2,[0,2,4,95]⟩,
   ⟨13,[0,15,98]⟩,
   ⟨38,[0,1,2,3,4]⟩,
   ⟨7,[0,2,639]⟩,
   ⟨2,[0,1,3,85]⟩,
   ⟨5,[0,1,4,14]⟩,
   ⟨5,[0,36,40]⟩,
   ⟨3,[0,1,10,25]⟩,
   ⟨3,[0,8,62]⟩,
   ⟨13,[0,3,4,72]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨3,[0,1,874]⟩,
   ⟨2,[0,15,99]⟩,
   ⟨2,[0,1,6,102]⟩,
   ⟨5,[0,1321]⟩,
   ⟨2,[0,1322]⟩,
   ⟨2,[0,3,9,19]⟩,
   ⟨3,[0,1,880]⟩,
   ⟨3,[0,1,10,63]⟩,
   ⟨6,[0,1,2,117]⟩,
   ⟨7,[0,3,4,74]⟩,
   ⟨13,[0,2,663]⟩,
   ⟨2,[0,2,5,48]⟩,
   ⟨2,[0,1,890]⟩,
   ⟨3,[0,1,895]⟩,
   ⟨7,[0,1,8]⟩,
   ⟨2,[0,5,190]⟩,
   ⟨3,[0,1,4,155]⟩,
   ⟨11,[0,1,8,28]⟩,
   ⟨2,[0,1039]⟩,
   ⟨3,[0,1,23,29]⟩,
   ⟨2,[0,4,218]⟩,
   ⟨2,[0,24,36]⟩,
   ⟨3,[0,500]⟩,
   ⟨2,[0,1,2,32]⟩,
   ⟨29,[0,1,2,54]⟩,
   ⟨7,[0,1,370]⟩,
   ⟨2,[0,1,5,6,14]⟩,
   ⟨17,[0,1,2,5]⟩,
   ⟨5,[0,1,371]⟩,
   ⟨3,[0,11,15]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1633 : Prefix digit 1633 :=
  extend_run done1585 tests1633 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1681 : List Test :=
  [⟨2,[0,1,8,87]⟩,
   ⟨7,[0,1,2,3,13]⟩,
   ⟨7,[0,1,5,6]⟩,
   ⟨5,[0,3,9,36]⟩,
   ⟨3,[0,1,4,162]⟩,
   ⟨2,[0,3,334]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨2,[0,1,275]⟩,
   ⟨7,[0,4,9,25]⟩,
   ⟨3,[0,2,6,7]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨3,[0]⟩,
   ⟨6,[0,1,2,7,8]⟩,
   ⟨2,[0,1378]⟩,
   ⟨6,[0,1,2,20]⟩,
   ⟨10,[0,1,11]⟩,
   ⟨2,[0,38,45]⟩,
   ⟨19,[0,1,3,4]⟩,
   ⟨2,[0,5,44]⟩,
   ⟨5,[0,1,640]⟩,
   ⟨6,[0,1,4,96]⟩,
   ⟨5,[0,1,941]⟩,
   ⟨2,[0,3,12,16]⟩,
   ⟨6,[0,1,8,93]⟩,
   ⟨2,[0,6,297]⟩,
   ⟨3,[0,1,495]⟩,
   ⟨3,[0,1,496]⟩,
   ⟨5,[0,1,15,27]⟩,
   ⟨2,[0,1,948]⟩,
   ⟨3,[0,1,502]⟩,
   ⟨10,[0,1,7]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨10,[0,1,507]⟩,
   ⟨19,[0,1,411]⟩,
   ⟨2,[0,15,120]⟩,
   ⟨2,[0,24,41]⟩,
   ⟨10,[0,1,664]⟩,
   ⟨2,[0,23,77]⟩,
   ⟨3,[0,2,3,4,8]⟩,
   ⟨3,[0,840]⟩,
   ⟨11,[0,1,415]⟩,
   ⟨7,[0,2,3,171]⟩,
   ⟨2,[0,1,960]⟩,
   ⟨2,[0,1,2,3,7]⟩,
   ⟨5,[0,1,3,4,5]⟩,
   ⟨5,[0,14,135]⟩,
   ⟨3,[0,1,5,26]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1681 : Prefix digit 1681 :=
  extend_run done1633 tests1681 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1729 : List Test :=
  [⟨3,[0,3,4,16]⟩,
   ⟨2,[0,1422]⟩,
   ⟨3,[0,1,525]⟩,
   ⟨2,[0,1109]⟩,
   ⟨10,[0,1,2,4,5,6]⟩,
   ⟨7,[0,1,2,8,15]⟩,
   ⟨6,[0,1,531]⟩,
   ⟨2,[0,1117]⟩,
   ⟨2,[0,1,6,72]⟩,
   ⟨3,[0,1,3,274]⟩,
   ⟨3,[0,1,5,10]⟩,
   ⟨2,[0,1124]⟩,
   ⟨5,[0,11,170]⟩,
   ⟨2,[0,1,2,204]⟩,
   ⟨5,[0,1,5,6,7]⟩,
   ⟨5,[0,1,6,131]⟩,
   ⟨17,[0,1,5,17]⟩,
   ⟨6,[0,4,5,18]⟩,
   ⟨2,[0,1440]⟩,
   ⟨2,[0,1,14,32]⟩,
   ⟨7,[0,1,254]⟩,
   ⟨2,[0,1,2,369]⟩,
   ⟨5,[0,1,7,123]⟩,
   ⟨12,[0,1,3,4,5]⟩,
   ⟨2,[0,1,12,15]⟩,
   ⟨2,[0,1145]⟩,
   ⟨11,[0,1,7,39]⟩,
   ⟨3,[0,112]⟩,
   ⟨3,[0,1,987]⟩,
   ⟨5,[0,1452]⟩,
   ⟨13,[0,1,2,4]⟩,
   ⟨3,[0,1,4,78]⟩,
   ⟨3,[0,1,3,10,17]⟩,
   ⟨2,[0,1,2,216]⟩,
   ⟨5,[0,5,11,22]⟩,
   ⟨3,[0,1,8,43]⟩,
   ⟨2,[0,1,2,27]⟩,
   ⟨5,[0,1460]⟩,
   ⟨6,[0,1,566]⟩,
   ⟨2,[0,1,717]⟩,
   ⟨7,[0,2,3,50]⟩,
   ⟨3,[0,903]⟩,
   ⟨2,[0,1,2,3,5]⟩,
   ⟨2,[0,1,21,39]⟩,
   ⟨5,[0,4,90]⟩,
   ⟨7,[0,3,665]⟩,
   ⟨3,[0,21,31]⟩,
   ⟨2,[0,1,8,109]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1729 : Prefix digit 1729 :=
  extend_run done1681 tests1729 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1777 : List Test :=
  [⟨2,[0,1,2,88]⟩,
   ⟨7,[0,1,6]⟩,
   ⟨7,[0,3,8,11]⟩,
   ⟨7,[0,1,2,33]⟩,
   ⟨3,[0,913]⟩,
   ⟨6,[0,1,2,10]⟩,
   ⟨2,[0,1180]⟩,
   ⟨3,[0,1,2,398]⟩,
   ⟨5,[0,3,671]⟩,
   ⟨6,[0,1,2,3,5,10]⟩,
   ⟨10,[0,1,3]⟩,
   ⟨3,[0,918]⟩,
   ⟨2,[0,3,20,22]⟩,
   ⟨22,[0,1,2,19]⟩,
   ⟨2,[0,2,13,45]⟩,
   ⟨2,[0,13,94]⟩,
   ⟨2,[0,1,742]⟩,
   ⟨5,[0,12,176]⟩,
   ⟨3,[0,1,2,406]⟩,
   ⟨2,[0,2,6,96]⟩,
   ⟨17,[0,2,833]⟩,
   ⟨2,[0,1,2,229]⟩,
   ⟨5,[0,1,10,16]⟩,
   ⟨2,[0,3,689]⟩,
   ⟨2,[0,1,357]⟩,
   ⟨11,[0,1,6]⟩,
   ⟨2,[0,2,4,5,10]⟩,
   ⟨2,[0,1,2,6,9]⟩,
   ⟨11,[0,1,89]⟩,
   ⟨3,[0,935]⟩,
   ⟨2,[0,2,560]⟩,
   ⟨2,[0,2,5,32]⟩,
   ⟨7,[0,2,850]⟩,
   ⟨5,[0,6,377]⟩,
   ⟨3,[0,224]⟩,
   ⟨34,[0,1,2,3,4]⟩,
   ⟨5,[0,1,116]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨14,[0,1,208]⟩,
   ⟨2,[0,4,542]⟩,
   ⟨11,[0,1518]⟩,
   ⟨5,[0,1,3,8,24]⟩,
   ⟨2,[0,1230]⟩,
   ⟨15,[0,1,7,26]⟩,
   ⟨5,[0,4,547]⟩,
   ⟨3,[0,413]⟩,
   ⟨2,[0,10,239]⟩,
   ⟨11,[0,1525]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1777 : Prefix digit 1777 :=
  extend_run done1729 tests1777 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1825 : List Test :=
  [⟨2,[0,1,3,188]⟩,
   ⟨3,[0,417]⟩,
   ⟨2,[0,1,2,11,13]⟩,
   ⟨2,[0,1,5,111]⟩,
   ⟨5,[0,1,3,4,5]⟩,
   ⟨5,[0,1536]⟩,
   ⟨2,[0,2,6,103]⟩,
   ⟨2,[0,1249]⟩,
   ⟨7,[0,2,3,45]⟩,
   ⟨17,[0,1,3,22]⟩,
   ⟨5,[0,3,9,52]⟩,
   ⟨2,[0,2,3,220]⟩,
   ⟨7,[0,1,171]⟩,
   ⟨2,[0,7,369]⟩,
   ⟨3,[0,1,632]⟩,
   ⟨3,[0,1,3,67]⟩,
   ⟨5,[0,1,3,4]⟩,
   ⟨6,[0,1,4,239]⟩,
   ⟨2,[0,1553]⟩,
   ⟨18,[0,1,2,5,13]⟩,
   ⟨7,[0,1,2,4,6]⟩,
   ⟨7,[0,5,8]⟩,
   ⟨5,[0,1,643]⟩,
   ⟨15,[0,1,4,241]⟩,
   ⟨3,[0,1,2,7,40]⟩,
   ⟨2,[0,1,2,3]⟩,
   ⟨7,[0,1,6,53]⟩,
   ⟨5,[0,1,8,10]⟩,
   ⟨7,[0,2,12,53]⟩,
   ⟨5,[0,1,71]⟩,
   ⟨6,[0,1,2,3,4]⟩,
   ⟨5,[0,5,520]⟩,
   ⟨5,[0,1572]⟩,
   ⟨2,[0,1281]⟩,
   ⟨5,[0,1,12]⟩,
   ⟨2,[0,1,1102]⟩,
   ⟨11,[0,1,2,23]⟩,
   ⟨2,[0,5,9,19]⟩,
   ⟨3,[0,1,2,4,5]⟩,
   ⟨7,[0,1,4,11]⟩,
   ⟨2,[0,1292]⟩,
   ⟨2,[0,42,60]⟩,
   ⟨6,[0,1,670]⟩,
   ⟨5,[0,1,1106]⟩,
   ⟨2,[0,25,56]⟩,
   ⟨3,[0,1,18,57]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨2,[0,2,4,45]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1825 : Prefix digit 1825 :=
  extend_run done1777 tests1825 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1873 : List Test :=
  [⟨3,[0,2,392]⟩,
   ⟨22,[0,1,2,6]⟩,
   ⟨2,[0,1,1113]⟩,
   ⟨5,[0,16,158]⟩,
   ⟨11,[0,1,3,84]⟩,
   ⟨69,[0,1,2,3,4]⟩,
   ⟨19,[0,1,3,120]⟩,
   ⟨17,[0,2,936]⟩,
   ⟨5,[0,1595]⟩,
   ⟨6,[0,3,10,54]⟩,
   ⟨5,[0,1,1121]⟩,
   ⟨5,[0,4,609]⟩,
   ⟨2,[0,20,136]⟩,
   ⟨3,[0,1,2,495]⟩,
   ⟨11,[0,1601]⟩,
   ⟨6,[0,2,943]⟩,
   ⟨2,[0,1,12,89]⟩,
   ⟨7,[0,1,2,7]⟩,
   ⟨2,[0,2,3,141]⟩,
   ⟨3,[0,1,13,34]⟩,
   ⟨12,[0,1,2,4,5]⟩,
   ⟨3,[0,1,14,32]⟩,
   ⟨3,[0,15,32]⟩,
   ⟨2,[0,1,3,26]⟩,
   ⟨2,[0,1,2,3,4,6]⟩,
   ⟨2,[0,8,207]⟩,
   ⟨2,[0,3,817]⟩,
   ⟨15,[0,1,8]⟩,
   ⟨29,[0,1,2,3,4,5]⟩,
   ⟨3,[0,4,123]⟩,
   ⟨2,[0,1621]⟩,
   ⟨7,[0,1,5,76]⟩,
   ⟨5,[0,1,3,41]⟩,
   ⟨2,[0,12,235]⟩,
   ⟨3,[0,1045]⟩,
   ⟨12,[0,1,2,17,18]⟩,
   ⟨3,[0,2,3,84]⟩,
   ⟨2,[0,1351]⟩,
   ⟨2,[0,1,723]⟩,
   ⟨2,[0,1,908]⟩,
   ⟨3,[0,1,6,197]⟩,
   ⟨2,[0,2,4,29]⟩,
   ⟨2,[0,1,912]⟩,
   ⟨10,[0,1,2,535]⟩,
   ⟨2,[0,1,915]⟩,
   ⟨2,[0,1,4,5,20]⟩,
   ⟨2,[0,3,18]⟩,
   ⟨13,[0,1,4,15]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1873 : Prefix digit 1873 :=
  extend_run done1825 tests1873 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1921 : List Test :=
  [⟨22,[0,1,2,3]⟩,
   ⟨2,[0,3,5,69]⟩,
   ⟨19,[0,1,21,56]⟩,
   ⟨13,[0,1,2,3,7]⟩,
   ⟨3,[0,1,2,146]⟩,
   ⟨10,[0,1,6,36]⟩,
   ⟨5,[0,1,4,163]⟩,
   ⟨3,[0,1,740]⟩,
   ⟨2,[0,7,262]⟩,
   ⟨2,[0,1371]⟩,
   ⟨5,[0,1,4,294]⟩,
   ⟨7,[0,2,368]⟩,
   ⟨2,[0,1,743]⟩,
   ⟨7,[0,1,626]⟩,
   ⟨3,[0,10,31]⟩,
   ⟨3,[0,1,5,261]⟩,
   ⟨2,[0,7,14,20]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨7,[0,1,2,3]⟩,
   ⟨5,[0,3,12,49]⟩,
   ⟨6,[0,2,4,5,8]⟩,
   ⟨3,[0,9,19]⟩,
   ⟨2,[0,1,1210]⟩,
   ⟨2,[0,4,673]⟩,
   ⟨2,[0,1,5,146]⟩,
   ⟨2,[0,1,4,13,14]⟩,
   ⟨10,[0,1,63]⟩,
   ⟨2,[0,28,112]⟩,
   ⟨11,[0,2,384]⟩,
   ⟨2,[0,1655]⟩,
   ⟨3,[0,1,2,565]⟩,
   ⟨5,[0,1,495]⟩,
   ⟨5,[0,1,649]⟩,
   ⟨5,[0,1,223]⟩,
   ⟨5,[0,1,290]⟩,
   ⟨7,[0,6,17,18]⟩,
   ⟨2,[0,1,1229]⟩,
   ⟨2,[0,1410]⟩,
   ⟨2,[0,3,900]⟩,
   ⟨7,[0,5,635]⟩,
   ⟨10,[0,1,2,590]⟩,
   ⟨2,[0,1,524]⟩,
   ⟨11,[0,1,7,15]⟩,
   ⟨5,[0,54,60]⟩,
   ⟨2,[0,1,2,4,5,6]⟩,
   ⟨2,[0,1,4,130]⟩,
   ⟨3,[0,1,17,78]⟩,
   ⟨6,[0,2,17,52]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1921 : Prefix digit 1921 :=
  extend_run done1873 tests1921 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests1969 : List Test :=
  [⟨6,[0,1,2,3,4,5]⟩,
   ⟨5,[0,1,1261]⟩,
   ⟨3,[0,1,396]⟩,
   ⟨2,[0,3,626]⟩,
   ⟨2,[0,1,20,39]⟩,
   ⟨11,[0,1,2,21]⟩,
   ⟨12,[0,2,3,10]⟩,
   ⟨7,[0,38,87]⟩,
   ⟨2,[0,1,24,55]⟩,
   ⟨2,[0,1,821]⟩,
   ⟨11,[0,35,96]⟩,
   ⟨3,[0,1,1270]⟩,
   ⟨2,[0,3,933]⟩,
   ⟨7,[0,1,2,369]⟩,
   ⟨13,[0,1,3,89]⟩,
   ⟨6,[0,1,3,4,5]⟩,
   ⟨3,[0,1143]⟩,
   ⟨2,[0,40,84]⟩,
   ⟨2,[0,14,145]⟩,
   ⟨2,[0,1454]⟩,
   ⟨6,[0,1,2,20]⟩,
   ⟨2,[0,3,651]⟩,
   ⟨2,[0,1,2,3,6]⟩,
   ⟨2,[0,2,791]⟩,
   ⟨2,[0,7,10,32]⟩,
   ⟨3,[0,1,5,10,18]⟩,
   ⟨11,[0,4,754]⟩,
   ⟨10,[0,1,3,162]⟩,
   ⟨6,[0,1,2,4,5,7]⟩,
   ⟨3,[0,12,94]⟩,
   ⟨2,[0,1,7,91]⟩,
   ⟨2,[0,1465]⟩,
   ⟨2,[0,1727]⟩,
   ⟨14,[0,1,2,88]⟩,
   ⟨3,[0,6,62]⟩,
   ⟨3,[0,1,2,7,16]⟩,
   ⟨3,[0,4,6,29]⟩,
   ⟨3,[0,919]⟩,
   ⟨7,[0,1,2,6,11]⟩,
   ⟨5,[0,5,701]⟩,
   ⟨2,[0,1,4,209]⟩,
   ⟨2,[0,1,5,8,24]⟩,
   ⟨5,[0,1749]⟩,
   ⟨17,[0,1,3,7,20]⟩,
   ⟨3,[0,1,6,266]⟩,
   ⟨10,[0,1,3,69]⟩,
   ⟨2,[0,2,5,122]⟩,
   ⟨2,[0,7,8,25]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done1969 : Prefix digit 1969 :=
  extend_run done1921 tests1969 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2017 : List Test :=
  [⟨10,[0,1,3,16]⟩,
   ⟨3,[0,2,8,24]⟩,
   ⟨6,[0,2,3,366]⟩,
   ⟨10,[0,1,9,54]⟩,
   ⟨17,[0,1,3,5,12]⟩,
   ⟨2,[0,23,168]⟩,
   ⟨5,[0,61,62]⟩,
   ⟨6,[0,1,2,3,4,5]⟩,
   ⟨3,[0,4,73]⟩,
   ⟨2,[0,7,30]⟩,
   ⟨3,[0,1,15,105]⟩,
   ⟨14,[0,1,8,38]⟩,
   ⟨6,[0,1,11,33]⟩,
   ⟨19,[0,1,2,63]⟩,
   ⟨7,[0,1,8,29]⟩,
   ⟨2,[0,10,11,22]⟩,
   ⟨7,[0,2,1130]⟩,
   ⟨23,[0,1,2,11,13]⟩,
   ⟨2,[0,2,4,5,18]⟩,
   ⟨17,[0,2,1133]⟩,
   ⟨7,[0,1,2,250]⟩,
   ⟨3,[0,1,3,7,52]⟩,
   ⟨5,[0,1783]⟩,
   ⟨5,[0,3,1007]⟩,
   ⟨2,[0,1784]⟩,
   ⟨3,[0,1,1376]⟩,
   ⟨2,[0,1,15,62]⟩,
   ⟨2,[0,1,2,20]⟩,
   ⟨5,[0,1,806]⟩,
   ⟨12,[0,1,5,362]⟩,
   ⟨6,[0,2,112]⟩,
   ⟨11,[0,1,3,193]⟩,
   ⟨5,[0,3,303]⟩,
   ⟨2,[0,2,1154]⟩,
   ⟨3,[0,2,3,4,5]⟩,
   ⟨3,[0,1260]⟩,
   ⟨13,[0,1,2,4,6]⟩,
   ⟨3,[0,1,940]⟩,
   ⟨2,[0,1561]⟩,
   ⟨17,[0,1,3,39]⟩,
   ⟨11,[0,1,3,4,85]⟩,
   ⟨10,[0,1,823]⟩,
   ⟨5,[0,47,88]⟩,
   ⟨6,[0,2,1172]⟩,
   ⟨26,[0,1,2,3,12]⟩,
   ⟨3,[0,1,9,12]⟩,
   ⟨6,[0,1,13,78]⟩,
   ⟨2,[0,1,2,464]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2017 : Prefix digit 2017 :=
  extend_run done1969 tests2017 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2065 : List Test :=
  [⟨2,[0,47,90]⟩,
   ⟨5,[0,1808]⟩,
   ⟨2,[0,1573]⟩,
   ⟨3,[0,1,3,598]⟩,
   ⟨2,[0,3,1037]⟩,
   ⟨2,[0,1,2,3,94]⟩,
   ⟨5,[0,5,795]⟩,
   ⟨5,[0,3,6,30]⟩,
   ⟨2,[0,3,13,70]⟩,
   ⟨3,[0,1,2,4,13]⟩,
   ⟨2,[0,6,10,25]⟩,
   ⟨2,[0,5,13,42]⟩,
   ⟨12,[0,1,2,3,4,10]⟩,
   ⟨3,[0,1,1413]⟩,
   ⟨5,[0,1,1111]⟩,
   ⟨6,[0,1,2,3,34]⟩,
   ⟨3,[0,82]⟩,
   ⟨19,[0,8,588]⟩,
   ⟨5,[0,3,12,24]⟩,
   ⟨31,[0,1,2,4,6]⟩,
   ⟨19,[0,1,3,38]⟩,
   ⟨2,[0,3,10,11]⟩,
   ⟨11,[0,1,5,227]⟩,
   ⟨7,[0,1,5,41]⟩,
   ⟨3,[0,4,116]⟩,
   ⟨13,[0,2,3,89]⟩,
   ⟨2,[0,3,19,49]⟩,
   ⟨11,[0,19,252]⟩,
   ⟨3,[0,275]⟩,
   ⟨2,[0,1,6,187]⟩,
   ⟨6,[0,1,4,11,14]⟩,
   ⟨14,[0,1,3,5,14]⟩,
   ⟨17,[0,1,2,3,4]⟩,
   ⟨3,[0,1,549]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨19,[0,1,2,3,8]⟩,
   ⟨14,[0,2,3,7]⟩,
   ⟨10,[0,1,3,89]⟩,
   ⟨7,[0,1,5,419]⟩,
   ⟨2,[0,2,954]⟩,
   ⟨10,[0,1,2,3,4,6]⟩,
   ⟨2,[0,1,37,52]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨2,[0,2,959]⟩,
   ⟨7,[0,1,3,288]⟩,
   ⟨7,[0,1,1153]⟩,
   ⟨2,[0,1619]⟩,
   ⟨2,[0,1620]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2065 : Prefix digit 2065 :=
  extend_run done2017 tests2065 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2113 : List Test :=
  [⟨2,[0,3,11,90]⟩,
   ⟨10,[0,1,13,159]⟩,
   ⟨5,[0,1,3,8]⟩,
   ⟨7,[0,1858]⟩,
   ⟨5,[0,1,367]⟩,
   ⟨2,[0,1,719]⟩,
   ⟨2,[0,1,13,15]⟩,
   ⟨3,[0,774]⟩,
   ⟨3,[0,1355]⟩,
   ⟨3,[0,3,7,50]⟩,
   ⟨3,[0,3,325]⟩,
   ⟨6,[0,1,3,119]⟩,
   ⟨2,[0,2,3,5,32]⟩,
   ⟨11,[0,2,603]⟩,
   ⟨7,[0,1,7,9]⟩,
   ⟨13,[0,1,4,15]⟩,
   ⟨5,[0,16,56]⟩,
   ⟨2,[0,1,1477]⟩,
   ⟨10,[0,1,3,11,12]⟩,
   ⟨2,[0,3,855]⟩,
   ⟨7,[0,1,8,9]⟩,
   ⟨29,[0,1,2,4,5]⟩,
   ⟨3,[0,1,1484]⟩,
   ⟨5,[0,1884]⟩,
   ⟨6,[0,1,8,159]⟩,
   ⟨2,[0,1887]⟩,
   ⟨11,[0,1,2,3,4,29]⟩,
   ⟨11,[0,1,2,3,63]⟩,
   ⟨3,[0,1,5,73]⟩,
   ⟨13,[0,1,2,182]⟩,
   ⟨19,[0,2,7,219]⟩,
   ⟨5,[0,1,7]⟩,
   ⟨5,[0,1,749]⟩,
   ⟨3,[0,3,579]⟩,
   ⟨2,[0,1648]⟩,
   ⟨3,[0,1,16,131]⟩,
   ⟨5,[0,1,10,40]⟩,
   ⟨5,[0,30,175]⟩,
   ⟨2,[0,1,2,3,14]⟩,
   ⟨3,[0,2,8,9]⟩,
   ⟨7,[0,1,2,4,6]⟩,
   ⟨2,[0,1,2,18]⟩,
   ⟨2,[0,1,2,94]⟩,
   ⟨3,[0,1,1504]⟩,
   ⟨11,[0,1,2]⟩,
   ⟨3,[0,1084]⟩,
   ⟨3,[0,3,7,20]⟩,
   ⟨3,[0,1,3,18,24]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2113 : Prefix digit 2113 :=
  extend_run done2065 tests2113 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2161 : List Test :=
  [⟨2,[0,1,10,130]⟩,
   ⟨3,[0,1,2,3,215]⟩,
   ⟨3,[0,4,5,17]⟩,
   ⟨3,[0,1,15,61]⟩,
   ⟨13,[0,1,230]⟩,
   ⟨10,[0,1,1522]⟩,
   ⟨7,[0,2,187]⟩,
   ⟨3,[0,2,736]⟩,
   ⟨2,[0,3,18,35]⟩,
   ⟨19,[0,1,2,55]⟩,
   ⟨7,[0,1912]⟩,
   ⟨10,[0,1,2,8,33]⟩,
   ⟨2,[0,8,17,26]⟩,
   ⟨2,[0,1,1245]⟩,
   ⟨11,[0,2,15,32]⟩,
   ⟨7,[0,1,121]⟩,
   ⟨11,[0,3,8,29]⟩,
   ⟨2,[0,1,2,10,36]⟩,
   ⟨2,[0,45,72]⟩,
   ⟨7,[0,1,2,8,15]⟩,
   ⟨2,[0,4,991]⟩,
   ⟨11,[0,2,13,32]⟩,
   ⟨3,[0,1,11,85]⟩,
   ⟨2,[0,1,2,4,5,8]⟩,
   ⟨6,[0,1,2,4,154]⟩,
   ⟨17,[0,1,2,94]⟩,
   ⟨2,[0,1689]⟩,
   ⟨2,[0,3,1191]⟩,
   ⟨5,[0,3,4,92]⟩,
   ⟨2,[0,1,2,3,4,5]⟩,
   ⟨3,[0,1434]⟩,
   ⟨3,[0,1,4,5]⟩,
   ⟨3,[0,1,2,23,29]⟩,
   ⟨2,[0,1697]⟩,
   ⟨5,[0,1,24,55]⟩,
   ⟨5,[0,1,5,6,9]⟩,
   ⟨2,[0,2,9,177]⟩,
   ⟨2,[0,8,13,36]⟩,
   ⟨2,[0,30,199]⟩,
   ⟨5,[0,1,3,4,5]⟩,
   ⟨10,[0,1,3,10,52]⟩,
   ⟨2,[0,1,2,272]⟩,
   ⟨31,[0,1,2,4]⟩,
   ⟨3,[0,2,3,8]⟩,
   ⟨3,[0,1,2,320]⟩,
   ⟨6,[0,6,10,62]⟩,
   ⟨6,[0,2,1375]⟩,
   ⟨3,[0,1,2,321]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2161 : Prefix digit 2161 :=
  extend_run done2113 tests2161 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2209 : List Test :=
  [⟨11,[0,1947]⟩,
   ⟨2,[0,1950]⟩,
   ⟨3,[0,26,45]⟩,
   ⟨2,[0,10,377]⟩,
   ⟨12,[0,1,2,3,4,5]⟩,
   ⟨3,[0,1,9,46]⟩,
   ⟨11,[0,1,2,4,18]⟩,
   ⟨19,[0,1,2,88]⟩,
   ⟨5,[0,1,1008]⟩,
   ⟨37,[0,2,9,189]⟩,
   ⟨3,[0,1,5,226]⟩,
   ⟨2,[0,1,2,53]⟩,
   ⟨14,[0,1,4,5]⟩,
   ⟨6,[0,1,2,15,27]⟩,
   ⟨5,[0,1,3,4,12]⟩,
   ⟨5,[0,37,177]⟩,
   ⟨3,[0,1,15,181]⟩,
   ⟨7,[0,1,2,4,55]⟩,
   ⟨5,[0,1963]⟩,
   ⟨5,[0,1,4,5,11]⟩,
   ⟨7,[0,2,3,4,5]⟩,
   ⟨17,[0,5,998]⟩,
   ⟨6,[0,1,2,510]⟩,
   ⟨3,[0,2,152]⟩,
   ⟨3,[0,1,1616]⟩,
   ⟨5,[0,1,13,39]⟩,
   ⟨2,[0,2,127]⟩,
   ⟨2,[0,1,4,5,81]⟩,
   ⟨2,[0,11,593]⟩,
   ⟨6,[0,2,154]⟩,
   ⟨3,[0,1,2,5,63]⟩,
   ⟨13,[0,1,3,7]⟩,
   ⟨6,[0,1,4,5,19]⟩,
   ⟨5,[0,14,508]⟩,
   ⟨11,[0,1,3,64]⟩,
   ⟨7,[0,1,2,3,5]⟩,
   ⟨3,[0,1,2,7,117]⟩,
   ⟨7,[0,2,10,51]⟩,
   ⟨11,[0,1,2,5,15]⟩,
   ⟨6,[0,2,4,13]⟩,
   ⟨3,[0,1237]⟩,
   ⟨2,[0,2,4,463]⟩,
   ⟨5,[0,1,1367]⟩,
   ⟨2,[0,1,924]⟩,
   ⟨5,[0,1991]⟩,
   ⟨6,[0,1,2,16,20]⟩,
   ⟨7,[0,1,3,7,37]⟩,
   ⟨13,[0,2,781]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2209 : Prefix digit 2209 :=
  extend_run done2161 tests2209 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2257 : List Test :=
  [⟨19,[0,2,245]⟩,
   ⟨7,[0,1,529]⟩,
   ⟨7,[0,1,2,20]⟩,
   ⟨3,[0,1,4,298]⟩,
   ⟨2,[0,9,457]⟩,
   ⟨2,[0,1,2,3,5,20]⟩,
   ⟨5,[0,9,726]⟩,
   ⟨2,[0,1,1385]⟩,
   ⟨3,[0,1,2,3,4]⟩,
   ⟨2,[0,42,178]⟩,
   ⟨10,[0,1,1657]⟩,
   ⟨2,[0,2007]⟩,
   ⟨3,[0,2,4,282]⟩,
   ⟨7,[0,1,2,4,5]⟩,
   ⟨2,[0,5,788]⟩,
   ⟨2,[0,2,18,113]⟩,
   ⟨3,[0,986]⟩,
   ⟨3,[0,1,14,233]⟩,
   ⟨3,[0,2,3,5,8]⟩,
   ⟨19,[0,2,1475]⟩,
   ⟨2,[0,1,2,3,4,5]⟩,
   ⟨18,[0,1,2,4,13]⟩,
   ⟨6,[0,1,2,55]⟩,
   ⟨7,[0,2028]⟩,
   ⟨2,[0,4,1137]⟩,
   ⟨2,[0,6,976]⟩,
   ⟨2,[0,1,2,3,4,10]⟩,
   ⟨2,[0,1,1413]⟩,
   ⟨2,[0,1,8,431]⟩,
   ⟨11,[0,1,5,89]⟩,
   ⟨2,[0,1,966]⟩,
   ⟨6,[0,2,70]⟩,
   ⟨10,[0,1,190]⟩,
   ⟨2,[0,14,344]⟩,
   ⟨2,[0,25,183]⟩,
   ⟨2,[0,3,1061]⟩,
   ⟨29,[0,1,3,5,6]⟩,
   ⟨5,[0,1,244]⟩,
   ⟨3,[0,2,187]⟩,
   ⟨7,[0,3,18,91]⟩,
   ⟨2,[0,1,2,3,4,5]⟩,
   ⟨2,[0,1,7,9,32]⟩,
   ⟨2,[0,14,352]⟩,
   ⟨3,[0,2,3,9]⟩,
   ⟨2,[0,2,9,137]⟩,
   ⟨29,[0,1,2,4,5]⟩,
   ⟨2,[0,1,2,26]⟩,
   ⟨2,[0,5,842]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2257 : Prefix digit 2257 :=
  extend_run done2209 tests2257 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2305 : List Test :=
  [⟨11,[0,1,2,3,21]⟩,
   ⟨12,[0,1,2,431]⟩,
   ⟨2,[0,8,905]⟩,
   ⟨19,[0,1,2,3,4,6]⟩,
   ⟨10,[0,6,15,55]⟩,
   ⟨3,[0,3,110]⟩,
   ⟨2,[0,1,2,5,201]⟩,
   ⟨10,[0,1,2,798]⟩,
   ⟨6,[0,2,3,4,21]⟩,
   ⟨6,[0,1,3,656]⟩,
   ⟨2,[0,2,5,285]⟩,
   ⟨17,[0,1,4,113]⟩,
   ⟨3,[0,2,62]⟩,
   ⟨2,[0,2075]⟩,
   ⟨2,[0,1,30,118]⟩,
   ⟨2,[0,1870]⟩,
   ⟨31,[0,1,2,4,7]⟩,
   ⟨5,[0,6,1032]⟩,
   ⟨3,[0,4,20,21]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨2,[0,1,23,91]⟩,
   ⟨14,[0,1,4,16]⟩,
   ⟨3,[0,15,197]⟩,
   ⟨2,[0,4,952]⟩,
   ⟨2,[0,1,3,7,10]⟩,
   ⟨6,[0,1,2,3,4,29]⟩,
   ⟨2,[0,1,1491]⟩,
   ⟨7,[0,1,2,5]⟩,
   ⟨2,[0,6,15,61]⟩,
   ⟨3,[0,1,1753]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨5,[0,14,645]⟩,
   ⟨2,[0,1897]⟩,
   ⟨3,[0,40,73]⟩,
   ⟨5,[0,1,1215]⟩,
   ⟨3,[0,10,180]⟩,
   ⟨2,[0,1,43,50]⟩,
   ⟨2,[0,8,955]⟩,
   ⟨5,[0,1,4,389]⟩,
   ⟨3,[0,1,2,3,26]⟩,
   ⟨7,[0,1,3,91]⟩,
   ⟨2,[0,2,1587]⟩,
   ⟨2,[0,2111]⟩,
   ⟨11,[0,2,4,12]⟩,
   ⟨5,[0,46,211]⟩,
   ⟨2,[0,2,9,42]⟩,
   ⟨2,[0,1,2,3,215]⟩,
   ⟨3,[0,10,102]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2305 : Prefix digit 2305 :=
  extend_run done2257 tests2305 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2353 : List Test :=
  [⟨3,[0,1,30,130]⟩,
   ⟨3,[0,1671]⟩,
   ⟨3,[0,2,739]⟩,
   ⟨2,[0,2,8,202]⟩,
   ⟨2,[0,3,1462]⟩,
   ⟨2,[0,1,1533]⟩,
   ⟨6,[0,4,1279]⟩,
   ⟨10,[0,1,3,4,5]⟩,
   ⟨3,[0,2,30,48]⟩,
   ⟨13,[0,2,1609]⟩,
   ⟨11,[0,2,5,101]⟩,
   ⟨11,[0,1,2,590]⟩,
   ⟨2,[0,4,1282]⟩,
   ⟨5,[0,3,1469]⟩,
   ⟨2,[0,1,7,365]⟩,
   ⟨3,[0,1,4,6,39]⟩,
   ⟨5,[0,3,1472]⟩,
   ⟨2,[0,33,176]⟩,
   ⟨3,[0,13,265]⟩,
   ⟨2,[0,1,3,5,71]⟩,
   ⟨7,[0,1,2,7,13]⟩,
   ⟨6,[0,1,11,85]⟩,
   ⟨5,[0,1,3,1016]⟩,
   ⟨5,[0,1,13,135]⟩,
   ⟨5,[0,1,156]⟩,
   ⟨6,[0,1,2,705]⟩,
   ⟨11,[0,2,28,100]⟩,
   ⟨13,[0,1,2,7,31]⟩,
   ⟨6,[0,1,4,10,61]⟩,
   ⟨3,[0,1,2,3,104]⟩,
   ⟨37,[0,1,2,3,4,5]⟩,
   ⟨3,[0,1,15,287]⟩,
   ⟨5,[0,50,209]⟩,
   ⟨2,[0,1,3,8,23]⟩,
   ⟨5,[0,1,4,5]⟩,
   ⟨10,[0,1,2,4,17]⟩,
   ⟨3,[0,1,52,81]⟩,
   ⟨2,[0,1,1564]⟩,
   ⟨15,[0,1,2,719]⟩,
   ⟨19,[0,1,2,4,5]⟩,
   ⟨7,[0,1,4,44]⟩,
   ⟨2,[0,1,2,1179]⟩,
   ⟨3,[0,9,387]⟩,
   ⟨14,[0,1,2,106]⟩,
   ⟨7,[0,1,5,528]⟩,
   ⟨7,[0,1,324]⟩,
   ⟨2,[0,2,12,243]⟩,
   ⟨11,[0,4,7,240]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2353 : Prefix digit 2353 :=
  extend_run done2305 tests2353 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2401 : List Test :=
  [⟨6,[0,1,10,267]⟩,
   ⟨17,[0,1,2,274]⟩,
   ⟨3,[0,1,2,1194]⟩,
   ⟨2,[0,1,2,1195]⟩,
   ⟨14,[0,1,1586]⟩,
   ⟨2,[0,1,1588]⟩,
   ⟨7,[0,1,2,7,75]⟩,
   ⟨5,[0,41,278]⟩,
   ⟨3,[0,6,197]⟩,
   ⟨2,[0,1,37,122]⟩,
   ⟨6,[0,1,11,94]⟩,
   ⟨3,[0,1,12,385]⟩,
   ⟨23,[0,1,2,4,6]⟩,
   ⟨2,[0,1,1836]⟩,
   ⟨2,[0,18,361]⟩,
   ⟨5,[0,1,3,4,12]⟩,
   ⟨5,[0,3,17,139]⟩,
   ⟨13,[0,1,15,181]⟩,
   ⟨2,[0,4,10,96]⟩,
   ⟨15,[0,1,1442]⟩,
   ⟨5,[0,3,31,74]⟩,
   ⟨6,[0,1,9,13,14]⟩,
   ⟨6,[0,1,2,510]⟩,
   ⟨2,[0,83,141]⟩,
   ⟨2,[0,7,17,63]⟩,
   ⟨17,[0,2,1680]⟩,
   ⟨5,[0,3,1568]⟩,
   ⟨2,[0,1,2,3,5,15]⟩,
   ⟨5,[0,1,712]⟩,
   ⟨5,[0,10,412]⟩,
   ⟨2,[0,11,594]⟩,
   ⟨3,[0,1,22,37]⟩,
   ⟨10,[0,1,2,9,81]⟩,
   ⟨6,[0,2,5,19]⟩,
   ⟨2,[0,2,755]⟩,
   ⟨2,[0,1,1003]⟩,
   ⟨10,[0,1,3,4,18]⟩,
   ⟨2,[0,1,56,89]⟩,
   ⟨2,[0,1,2,3,5,32]⟩,
   ⟨5,[0,1,1869]⟩,
   ⟨5,[0,1,465]⟩,
   ⟨7,[0,1,5,10]⟩,
   ⟨11,[0,1,2,8,20]⟩,
   ⟨5,[0,2202]⟩,
   ⟨5,[0,1,3,567]⟩,
   ⟨3,[0,1787]⟩,
   ⟨6,[0,1,1490]⟩,
   ⟨2,[0,2,1450]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2401 : Prefix digit 2401 :=
  extend_run done2353 tests2401 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2449 : List Test :=
  [⟨5,[0,1,529]⟩,
   ⟨2,[0,5,1344]⟩,
   ⟨10,[0,1,3,4,5]⟩,
   ⟨17,[0,1,2,3,5,20]⟩,
   ⟨3,[0,1,3,4,105]⟩,
   ⟨3,[0,2,3,4,5]⟩,
   ⟨3,[0,2,251]⟩,
   ⟨5,[0,5,1353]⟩,
   ⟨2,[0,1,2,1289]⟩,
   ⟨3,[0,28,89]⟩,
   ⟨2,[0,1,1901]⟩,
   ⟨2,[0,2008]⟩,
   ⟨41,[0,1,2,3,5]⟩,
   ⟨2,[0,3,812]⟩,
   ⟨5,[0,1,1395]⟩,
   ⟨5,[0,1,3,12,51]⟩,
   ⟨3,[0,1,2,3,4,6]⟩,
   ⟨2,[0,2014]⟩,
   ⟨5,[0,2224]⟩,
   ⟨7,[0,31,433]⟩,
   ⟨2,[0,2020]⟩,
   ⟨3,[0,1,4,7,47]⟩,
   ⟨12,[0,1,2,5,127]⟩,
   ⟨7,[0,1,2,4,13]⟩,
   ⟨5,[0,3,4,9,42]⟩,
   ⟨2,[0,10,1008]⟩,
   ⟨23,[0,1,2,3]⟩,
   ⟨11,[0,1,1420]⟩,
   ⟨7,[0,1,3,724]⟩,
   ⟨7,[0,1,10,20]⟩,
   ⟨17,[0,1,3,9,40]⟩,
   ⟨12,[0,1,2,5,22]⟩,
   ⟨2,[0,5,1390]⟩,
   ⟨3,[0,1,2,1333]⟩,
   ⟨7,[0,2,23,45]⟩,
   ⟨3,[0,3,1062]⟩,
   ⟨2,[0,1,10,138]⟩,
   ⟨2,[0,2,1502]⟩,
   ⟨5,[0,2248]⟩,
   ⟨2,[0,1,5,15,20]⟩,
   ⟨2,[0,3,8,221]⟩,
   ⟨2,[0,2,37,59]⟩,
   ⟨5,[0,4,8,278]⟩,
   ⟨10,[0,1,5,14,53]⟩,
   ⟨3,[0,2,105]⟩,
   ⟨3,[0,7,424]⟩,
   ⟨14,[0,1,2,26]⟩,
   ⟨7,[0,1,2,4,7,11]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2449 : Prefix digit 2449 :=
  extend_run done2401 tests2449 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2497 : List Test :=
  [⟨2,[0,2,1122]⟩,
   ⟨2,[0,68,122]⟩,
   ⟨10,[0,1,2,7,258]⟩,
   ⟨2,[0,1,1712]⟩,
   ⟨3,[0,5,572]⟩,
   ⟨3,[0,4,1200]⟩,
   ⟨23,[0,1,2,3,4,5]⟩,
   ⟨3,[0,3,826]⟩,
   ⟨13,[0,1,186]⟩,
   ⟨2,[0,1,4]⟩,
   ⟨7,[0,1,2,381]⟩,
   ⟨2,[0,3,5,377]⟩,
   ⟨13,[0,1,900]⟩,
   ⟨17,[0,1,2,3,5]⟩,
   ⟨2,[0,2,1545]⟩,
   ⟨2,[0,1,2,4,109]⟩,
   ⟨2,[0,1,3,7,23]⟩,
   ⟨5,[0,1,5,18,42]⟩,
   ⟨7,[0,1,2,4,7]⟩,
   ⟨11,[0,4,42,51]⟩,
   ⟨2,[0,1,1736]⟩,
   ⟨3,[0,1,6,11,56]⟩,
   ⟨5,[0,1,3,5]⟩,
   ⟨5,[0,1,9,11,15]⟩,
   ⟨6,[0,2,1803]⟩,
   ⟨2,[0,1,1743]⟩,
   ⟨10,[0,1,4,16]⟩,
   ⟨3,[0,1,2,1398]⟩,
   ⟨3,[0,1,6,107]⟩,
   ⟨5,[0,4,13,180]⟩,
   ⟨17,[0,1,2,549]⟩,
   ⟨7,[0,1,2,4,5]⟩,
   ⟨2,[0,3,12,155]⟩,
   ⟨2,[0,1,8,208]⟩,
   ⟨5,[0,91,186]⟩,
   ⟨6,[0,2,3,91]⟩,
   ⟨2,[0,53,319]⟩,
   ⟨2,[0,1,19,81]⟩,
   ⟨2,[0,1,2,519]⟩,
   ⟨5,[0,1,261]⟩,
   ⟨5,[0,1,5,6]⟩,
   ⟨3,[0,1,49,55]⟩,
   ⟨3,[0,1,1624]⟩,
   ⟨5,[0,1,5,9,17]⟩,
   ⟨3,[0,1,74,92]⟩,
   ⟨19,[0,1,2,3,4]⟩,
   ⟨3,[0,2,6,443]⟩,
   ⟨2,[0,2117]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2497 : Prefix digit 2497 :=
  extend_run done2449 tests2497 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2545 : List Test :=
  [⟨17,[0,1,4,23]⟩,
   ⟨2,[0,3,1718]⟩,
   ⟨2,[0,16,882]⟩,
   ⟨13,[0,2309]⟩,
   ⟨6,[0,1,2,3,100]⟩,
   ⟨2,[0,1,1988]⟩,
   ⟨7,[0,1,2,879]⟩,
   ⟨5,[0,1,1537]⟩,
   ⟨19,[0,1,3,192]⟩,
   ⟨2,[0,1,3,4,147]⟩,
   ⟨31,[0,1,2,3,4,5]⟩,
   ⟨2,[0,3,1746]⟩,
   ⟨2,[0,1,52,81]⟩,
   ⟨2,[0,1,4,681]⟩,
   ⟨11,[0,1,5,1055]⟩,
   ⟨2,[0,81,128]⟩,
   ⟨6,[0,2,16,312]⟩,
   ⟨2,[0,1,21,214]⟩,
   ⟨7,[0,1,2,152]⟩,
   ⟨2,[0,5,35,37]⟩,
   ⟨7,[0,2352]⟩,
   ⟨5,[0,1,4,8,46]⟩,
   ⟨14,[0,1,2,1485]⟩,
   ⟨17,[0,1,5,533]⟩,
   ⟨2,[0,8,18,81]⟩,
   ⟨2,[0,1,2,3,172]⟩,
   ⟨2,[0,2,6,9,15]⟩,
   ⟨2,[0,2,37,78]⟩,
   ⟨19,[0,1,6,71]⟩,
   ⟨6,[0,2,3,4,82]⟩,
   ⟨5,[0,1,11,94]⟩,
   ⟨2,[0,2,7,734]⟩,
   ⟨5,[0,1,1307]⟩,
   ⟨6,[0,1,1690]⟩,
   ⟨6,[0,1,5,1094]⟩,
   ⟨3,[0,7,17,20]⟩,
   ⟨2,[0,8,10,91]⟩,
   ⟨3,[0,1,2046]⟩,
   ⟨2,[0,6,1163]⟩,
   ⟨11,[0,1,2,71]⟩,
   ⟨2,[0,2,3,4,7]⟩,
   ⟨2,[0,1,2,6,87]⟩,
   ⟨6,[0,2,17,335]⟩,
   ⟨3,[0,2,3,4,5]⟩,
   ⟨2,[0,1,2,4,6]⟩,
   ⟨10,[0,1,2,3,451]⟩,
   ⟨17,[0,1,1275]⟩,
   ⟨6,[0,1,4,8,89]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2545 : Prefix digit 2545 :=
  extend_run done2497 tests2545 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2593 : List Test :=
  [⟨23,[0,1,3,55]⟩,
   ⟨3,[0,1,2,1531]⟩,
   ⟨2,[0,1,2,3,5]⟩,
   ⟨7,[0,2,3,26,45]⟩,
   ⟨3,[0,1,2062]⟩,
   ⟨2,[0,3,1566]⟩,
   ⟨2,[0,2193]⟩,
   ⟨3,[0,1519]⟩,
   ⟨3,[0,1,3,1411]⟩,
   ⟨2,[0,1,1734]⟩,
   ⟨10,[0,1,465]⟩,
   ⟨6,[0,1,3,18,40]⟩,
   ⟨3,[0,2,582]⟩,
   ⟨11,[0,1,2,7,11]⟩,
   ⟨5,[0,1,4,407]⟩,
   ⟨2,[0,4,1407]⟩,
   ⟨5,[0,1,1071]⟩,
   ⟨14,[0,1,2,3,494]⟩,
   ⟨15,[0,1,3,31]⟩,
   ⟨19,[0,1,13,43]⟩,
   ⟨5,[0,1,358]⟩,
   ⟨2,[0,75,175]⟩,
   ⟨7,[0,1,2,710]⟩,
   ⟨2,[0,2410]⟩,
   ⟨3,[0,1,3,1441]⟩,
   ⟨17,[0,1,2,3,4,7,11]⟩,
   ⟨2,[0,5,1632]⟩,
   ⟨3,[0,1,3,7,61]⟩,
   ⟨7,[0,1,1088]⟩,
   ⟨2,[0,17,714]⟩,
   ⟨2,[0,3,4,14,48]⟩,
   ⟨31,[0,1,2,4,5]⟩,
   ⟨10,[0,1,2,3,4,6]⟩,
   ⟨7,[0,1,2,3,13,17]⟩,
   ⟨5,[0,1,148]⟩,
   ⟨6,[0,2,49,129]⟩,
   ⟨6,[0,1,33,303]⟩,
   ⟨6,[0,3,15,104]⟩,
   ⟨7,[0,2,16,410]⟩,
   ⟨38,[0,1,2,3,5]⟩,
   ⟨3,[0,1,2,4,624]⟩,
   ⟨2,[0,1,2134]⟩,
   ⟨3,[0,6,12,65]⟩,
   ⟨3,[0,1,14,687]⟩,
   ⟨5,[0,2435]⟩,
   ⟨17,[0,1,4,11]⟩,
   ⟨2,[0,3,6,7,44]⟩,
   ⟨2,[0,2,1969]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2593 : Prefix digit 2593 :=
  extend_run done2545 tests2593 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2641 : List Test :=
  [⟨17,[0,1,2,5,49]⟩,
   ⟨14,[0,1,2,6,61]⟩,
   ⟨3,[0,3,4,129]⟩,
   ⟨2,[0,1,5,15,20]⟩,
   ⟨2,[0,9,29,33]⟩,
   ⟨2,[0,3,7,723]⟩,
   ⟨13,[0,1,2,11,32]⟩,
   ⟨3,[0,2,4,5]⟩,
   ⟨5,[0,9,15,108]⟩,
   ⟨2,[0,3,7,464]⟩,
   ⟨3,[0,1,2,3,106]⟩,
   ⟨23,[0,1,3,4,5]⟩,
   ⟨6,[0,1,2,3,5,29]⟩,
   ⟨2,[0,11,973]⟩,
   ⟨5,[0,1,3,9,30]⟩,
   ⟨6,[0,1,3,6,211]⟩,
   ⟨7,[0,1,2,5,34]⟩,
   ⟨12,[0,1,3,16,132]⟩,
   ⟨10,[0,1,2,1629]⟩,
   ⟨2,[0,17,1050]⟩,
   ⟨2,[0,77,350]⟩,
   ⟨3,[0,1,2,3,853]⟩,
   ⟨2,[0,1,2,1641]⟩,
   ⟨6,[0,1,7,18,30]⟩,
   ⟨5,[0,10,1362]⟩,
   ⟨3,[0,1,2,11,70]⟩,
   ⟨7,[0,1,2,4]⟩,
   ⟨6,[0,1,4,1338]⟩,
   ⟨2,[0,3,5,243]⟩,
   ⟨2,[0,7,1278]⟩,
   ⟨6,[0,7,8,19]⟩,
   ⟨3,[0,1,217]⟩,
   ⟨6,[0,2,4,331]⟩,
   ⟨3,[0,1,1834]⟩,
   ⟨2,[0,1,2,7,19]⟩,
   ⟨3,[0,7,990]⟩,
   ⟨3,[0,18,498]⟩,
   ⟨3,[0,1883]⟩,
   ⟨22,[0,1,2,7,48]⟩,
   ⟨3,[0,2090]⟩,
   ⟨5,[0,1,6,366]⟩,
   ⟨3,[0,11,740]⟩,
   ⟨5,[0,1,25,76]⟩,
   ⟨2,[0,1,2,4,7,29]⟩,
   ⟨7,[0,2,1482]⟩,
   ⟨2,[0,1,35,347]⟩,
   ⟨14,[0,1,2,5,39]⟩,
   ⟨2,[0,1,20,595]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2641 : Prefix digit 2641 :=
  extend_run done2593 tests2641 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2689 : List Test :=
  [⟨2,[0,2,2031]⟩,
   ⟨5,[0,3,1937]⟩,
   ⟨10,[0,1,2,5,285]⟩,
   ⟨2,[0,3,5,672]⟩,
   ⟨6,[0,1,2,5,10,17]⟩,
   ⟨3,[0,1,3,1577]⟩,
   ⟨2,[0,31,544]⟩,
   ⟨3,[0,2,939]⟩,
   ⟨2,[0,2,40,114]⟩,
   ⟨2,[0,5,19,201]⟩,
   ⟨7,[0,1,2,4,5,15]⟩,
   ⟨3,[0,1,2,5,293]⟩,
   ⟨17,[0,1,2,3,4,5,7]⟩,
   ⟨17,[0,2,11,685]⟩,
   ⟨7,[0,1,7,59]⟩,
   ⟨3,[0,1,2,42]⟩,
   ⟨11,[0,1,1539]⟩,
   ⟨5,[0,5,1762]⟩,
   ⟨2,[0,3,1960]⟩,
   ⟨19,[0,1,2,3,4,5]⟩,
   ⟨3,[0,1,85,155]⟩,
   ⟨2,[0,1,43,69]⟩,
   ⟨2,[0,11,1071]⟩,
   ⟨2,[0,1,5,1055]⟩,
   ⟨3,[0,1,4,972]⟩,
   ⟨2,[0,5,1526]⟩,
   ⟨2,[0,2,22,110]⟩,
   ⟨2,[0,4,5,560]⟩,
   ⟨7,[0,2517]⟩,
   ⟨5,[0,56,583]⟩,
   ⟨5,[0,113,307]⟩,
   ⟨10,[0,4,39,122]⟩,
   ⟨3,[0,2,10,38]⟩,
   ⟨2,[0,11,21,85]⟩,
   ⟨5,[0,1,29,51]⟩,
   ⟨13,[0,1,2,3,172]⟩,
   ⟨2,[0,1,3,20,146]⟩,
   ⟨3,[0,1,2,1754]⟩,
   ⟨7,[0,1,1592]⟩,
   ⟨7,[0,2,72,129]⟩,
   ⟨7,[0,1,1307]⟩,
   ⟨6,[0,1,2,3,4,5]⟩,
   ⟨2,[0,1,10,36]⟩,
   ⟨2,[0,1,11,309]⟩,
   ⟨2,[0,1,2053]⟩,
   ⟨5,[0,8,23,123]⟩,
   ⟨6,[0,1,2,3,719]⟩,
   ⟨7,[0,9,1543]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2689 : Prefix digit 2689 :=
  extend_run done2641 tests2689 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2737 : List Test :=
  [⟨2,[0,26,728]⟩,
   ⟨3,[0,1,2,4,23]⟩,
   ⟨7,[0,1,2,122]⟩,
   ⟨2,[0,3,2021]⟩,
   ⟨2,[0,17,18,71]⟩,
   ⟨2,[0,1,13,20,36]⟩,
   ⟨2,[0,1,6,1323]⟩,
   ⟨3,[0,2,3,1188]⟩,
   ⟨2,[0,1,2,3,4,5]⟩,
   ⟨2,[0,1,3,1411]⟩,
   ⟨2,[0,2,4,1299]⟩,
   ⟨7,[0,1,9,322]⟩,
   ⟨3,[0,27,479]⟩,
   ⟨7,[0,1,2,3,4,34]⟩,
   ⟨7,[0,1,1888]⟩,
   ⟨2,[0,22,870]⟩,
   ⟨2,[0,8,1659]⟩,
   ⟨22,[0,1,2,5,10]⟩,
   ⟨5,[0,1,2095]⟩,
   ⟨3,[0,4,1414]⟩,
   ⟨2,[0,1,2,16,18]⟩,
   ⟨2,[0,3,8,898]⟩,
   ⟨3,[0,20,637]⟩,
   ⟨3,[0,114,115]⟩,
   ⟨7,[0,2,4,5,48]⟩,
   ⟨2,[0,1,7,1315]⟩,
   ⟨5,[0,1,3,698]⟩,
   ⟨5,[0,1,1088]⟩,
   ⟨6,[0,1,4,5,115]⟩,
   ⟨2,[0,1,2,3,13,17]⟩,
   ⟨2,[0,3,12,654]⟩,
   ⟨5,[0,1,24,40]⟩,
   ⟨13,[0,2,34,328]⟩,
   ⟨3,[0,1,3,16,43]⟩,
   ⟨17,[0,1,10,14]⟩,
   ⟨10,[0,1,2,3,4]⟩,
   ⟨2,[0,6,7,63]⟩,
   ⟨3,[0,3,501]⟩,
   ⟨2,[0,1,1989]⟩,
   ⟨7,[0,2,10,14,51]⟩,
   ⟨3,[0,2,4,11,13]⟩,
   ⟨19,[0,9,32,85]⟩,
   ⟨13,[0,2,15,713]⟩,
   ⟨3,[0,5,825]⟩,
   ⟨2,[0,1,8,551]⟩,
   ⟨2,[0,1,2143]⟩,
   ⟨2,[0,36,951]⟩,
   ⟨5,[0,4,6,19,33]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2737 : Prefix digit 2737 :=
  extend_run done2689 tests2737 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2785 : List Test :=
  [⟨2,[0,2602]⟩,
   ⟨17,[0,1,2,3,5,29]⟩,
   ⟨2,[0,3,4,969]⟩,
   ⟨26,[0,1,2,3,4]⟩,
   ⟨5,[0,1,2347]⟩,
   ⟨3,[0,22,945]⟩,
   ⟨2,[0,1,1676]⟩,
   ⟨17,[0,1,2,4]⟩,
   ⟨7,[0,21,1257]⟩,
   ⟨3,[0,1,2,51,100]⟩,
   ⟨3,[0,2,3,4]⟩,
   ⟨7,[0,2,1710]⟩,
   ⟨29,[0,1,2,3]⟩,
   ⟨5,[0,1,3,4,71]⟩,
   ⟨17,[0,2,7,8,155]⟩,
   ⟨6,[0,1,217]⟩,
   ⟨5,[0,1,3,4,52]⟩,
   ⟨2,[0,1,2037]⟩,
   ⟨2,[0,4,1771]⟩,
   ⟨7,[0,1,1488]⟩,
   ⟨14,[0,2,3,4]⟩,
   ⟨2,[0,1,28,70]⟩,
   ⟨5,[0,1,1962]⟩,
   ⟨2,[0,7,46,97]⟩,
   ⟨3,[0,1,2,4,5]⟩,
   ⟨17,[0,1,2,3,4,5]⟩,
   ⟨2,[0,2489]⟩,
   ⟨2,[0,16,1116]⟩,
   ⟨5,[0,10,53,60]⟩,
   ⟨3,[0,1,33,106]⟩,
   ⟨13,[0,1,3,37]⟩,
   ⟨3,[0,2,19,246]⟩,
   ⟨3,[0,13,700]⟩,
   ⟨14,[0,1,2,28,88]⟩,
   ⟨2,[0,3,1222]⟩,
   ⟨6,[0,2,4,1468]⟩,
   ⟨2,[0,32,1079]⟩,
   ⟨2,[0,2,2045]⟩,
   ⟨5,[0,2654]⟩,
   ⟨11,[0,2,15,180]⟩,
   ⟨31,[0,1,3,4,5]⟩,
   ⟨6,[0,1,2,3,753]⟩,
   ⟨2,[0,25,948]⟩,
   ⟨11,[0,14,22,108]⟩,
   ⟨3,[0,1687]⟩,
   ⟨3,[0,1,3,7,149]⟩,
   ⟨3,[0,52,365]⟩,
   ⟨3,[0,1,2,3,4,5]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2785 : Prefix digit 2785 :=
  extend_run done2737 tests2785 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2833 : List Test :=
  [⟨6,[0,3,4,1372]⟩,
   ⟨2,[0,5,1987]⟩,
   ⟨2,[0,7,1892]⟩,
   ⟨6,[0,1,3,1148]⟩,
   ⟨5,[0,1,29,281]⟩,
   ⟨5,[0,1,1576]⟩,
   ⟨11,[0,2669]⟩,
   ⟨3,[0,1,14,674]⟩,
   ⟨5,[0,2672]⟩,
   ⟨3,[0,1,2430]⟩,
   ⟨26,[0,1,3,5,17,36]⟩,
   ⟨7,[0,1,2,18,24]⟩,
   ⟨2,[0,1,55,101]⟩,
   ⟨7,[0,2,5,1463]⟩,
   ⟨5,[0,4,21,426]⟩,
   ⟨3,[0,3,4,1095]⟩,
   ⟨7,[0,1,2,5,147]⟩,
   ⟨3,[0,2,22,25]⟩,
   ⟨17,[0,1,2,4,386]⟩,
   ⟨2,[0,1,4,1720]⟩,
   ⟨5,[0,2680]⟩,
   ⟨2,[0,1,2246]⟩,
   ⟨3,[0,1,2140]⟩,
   ⟨21,[0,1,2,4,26]⟩,
   ⟨6,[0,1,3,4,7,114]⟩,
   ⟨17,[0,1,2050]⟩,
   ⟨5,[0,1,439]⟩,
   ⟨2,[0,2,21,60]⟩,
   ⟨5,[0,30,1209]⟩,
   ⟨15,[0,1,3,4,5]⟩,
   ⟨6,[0,3,8,36]⟩,
   ⟨3,[0,1,36,683]⟩,
   ⟨3,[0,8,1364]⟩,
   ⟨2,[0,1,142,193]⟩,
   ⟨10,[0,1,2067]⟩,
   ⟨2,[0,1,12,44]⟩,
   ⟨5,[0,1,1631]⟩,
   ⟨2,[0,4,8,961]⟩,
   ⟨2,[0,2556]⟩,
   ⟨2,[0,1,28,429]⟩,
   ⟨5,[0,3,7,15,84]⟩,
   ⟨2,[0,1,2,3,4,34]⟩,
   ⟨10,[0,1,3,4,188]⟩,
   ⟨3,[0,1,2,2022]⟩,
   ⟨3,[0,4,1105]⟩,
   ⟨2,[0,2,9,1204]⟩,
   ⟨3,[0,1,1851]⟩,
   ⟨2,[0,1,2483]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2833 : Prefix digit 2833 :=
  extend_run done2785 tests2833 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2881 : List Test :=
  [⟨3,[0,2,6,581]⟩,
   ⟨6,[0,1,2294]⟩,
   ⟨7,[0,3,2256]⟩,
   ⟨13,[0,1,2,3,6,8]⟩,
   ⟨7,[0,1,2,1120]⟩,
   ⟨6,[0,1,2,8,13]⟩,
   ⟨3,[0,1,7,16,171]⟩,
   ⟨2,[0,2726]⟩,
   ⟨3,[0,1,62,492]⟩,
   ⟨2,[0,1,2502]⟩,
   ⟨6,[0,1,2,3,4,12,20]⟩,
   ⟨2,[0,86,505]⟩,
   ⟨2,[0,3,2270]⟩,
   ⟨6,[0,1,2,13,28]⟩,
   ⟨3,[0,14,340]⟩,
   ⟨2,[0,2,3,1794]⟩,
   ⟨3,[0,2035]⟩,
   ⟨23,[0,1,2,3,4]⟩,
   ⟨15,[0,1,2,2079]⟩,
   ⟨5,[0,1,3,1975]⟩,
   ⟨14,[0,1,4,5,7,9]⟩,
   ⟨13,[0,2,4,396]⟩,
   ⟨39,[0,1,1814]⟩,
   ⟨2,[0,2616]⟩,
   ⟨2,[0,1,11,1408]⟩,
   ⟨7,[0,2745]⟩,
   ⟨2,[0,5,2146]⟩,
   ⟨3,[0,1,5,1805]⟩,
   ⟨6,[0,1,2,4,5]⟩,
   ⟨3,[0,14,639]⟩,
   ⟨3,[0,1,18,136]⟩,
   ⟨2,[0,5,6,878]⟩,
   ⟨3,[0,1,5,1425]⟩,
   ⟨10,[0,1,2,3,1176]⟩,
   ⟨14,[0,1,2,4,5,12]⟩,
   ⟨10,[0,1,2,3,4,6,48]⟩,
   ⟨7,[0,14,1777]⟩,
   ⟨6,[0,1,2,3,4,13]⟩,
   ⟨2,[0,2,2247]⟩,
   ⟨3,[0,1,2274]⟩,
   ⟨5,[0,3,5,12,197]⟩,
   ⟨2,[0,2771]⟩,
   ⟨3,[0,1,2,3,8,287]⟩,
   ⟨10,[0,7,2063]⟩,
   ⟨3,[0,1,3,1682]⟩,
   ⟨19,[0,1,2,12,50]⟩,
   ⟨13,[0,1,2,6,17]⟩,
   ⟨13,[0,1,6,1348]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2881 : Prefix digit 2881 :=
  extend_run done2833 tests2881 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2929 : List Test :=
  [⟨5,[0,1,2207]⟩,
   ⟨2,[0,2,1431]⟩,
   ⟨19,[0,1,2,5,303]⟩,
   ⟨2,[0,2,17,780]⟩,
   ⟨2,[0,4,37]⟩,
   ⟨3,[0,1,1614]⟩,
   ⟨34,[0,1,2,3,4,5]⟩,
   ⟨2,[0,1,13,690]⟩,
   ⟨10,[0,1,2,3,4,5]⟩,
   ⟨3,[0,1,2,3,12,76]⟩,
   ⟨34,[0,1,2,3,5,10]⟩,
   ⟨2,[0,1,2,3,1542]⟩,
   ⟨2,[0,6,2148]⟩,
   ⟨7,[0,1,2,6,43]⟩,
   ⟨3,[0,2,4,1540]⟩,
   ⟨2,[0,1,5,18,308]⟩,
   ⟨2,[0,7,2125]⟩,
   ⟨13,[0,3,41,552]⟩,
   ⟨2,[0,3,2402]⟩,
   ⟨2,[0,4,35,260]⟩,
   ⟨6,[0,1,2,1863]⟩,
   ⟨2,[0,1,4,8,47]⟩,
   ⟨2,[0,1,2153]⟩,
   ⟨7,[0,3,2412]⟩,
   ⟨6,[0,1,3,1905]⟩,
   ⟨3,[0,1,2,1875]⟩,
   ⟨6,[0,1,2,9,216]⟩,
   ⟨3,[0,11,12,91]⟩,
   ⟨3,[0,2551]⟩,
   ⟨7,[0,2,6,15,212]⟩,
   ⟨5,[0,1,4,493]⟩,
   ⟨43,[0,1,2,4,14,54]⟩,
   ⟨19,[0,1,2,4,20]⟩,
   ⟨5,[0,1,3,12,273]⟩,
   ⟨2,[0,7,2159]⟩,
   ⟨17,[0,1,2,3,4,38]⟩,
   ⟨3,[0,1,130,404]⟩,
   ⟨5,[0,1,2635]⟩,
   ⟨2,[0,1,1851]⟩,
   ⟨7,[0,1,2289]⟩,
   ⟨7,[0,1,2104]⟩,
   ⟨5,[0,1,7,1837]⟩,
   ⟨3,[0,1,2064]⟩,
   ⟨19,[0,1,3,5,299]⟩,
   ⟨3,[0,2,2360]⟩,
   ⟨2,[0,9,2047]⟩,
   ⟨3,[0,11,22,100]⟩,
   ⟨2,[0,1,2,4,5,176]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2929 : Prefix digit 2929 :=
  extend_run done2881 tests2929 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests2977 : List Test :=
  [⟨47,[0,1,2,4,10,22]⟩,
   ⟨3,[0,1,2,3,4,193]⟩,
   ⟨6,[0,1,2,2253]⟩,
   ⟨2,[0,26,28,62]⟩,
   ⟨2,[0,4,13]⟩,
   ⟨2,[0,5,2290]⟩,
   ⟨2,[0,1,2087]⟩,
   ⟨2,[0,2,2538]⟩,
   ⟨5,[0,5,8,1231]⟩,
   ⟨3,[0,2,18,55]⟩,
   ⟨3,[0,19,687]⟩,
   ⟨5,[0,1,2139]⟩,
   ⟨2,[0,366,401]⟩,
   ⟨31,[0,1,2,3,4,5]⟩,
   ⟨2,[0,6,2025]⟩,
   ⟨10,[0,1,2,29,317]⟩,
   ⟨5,[0,1,4,707]⟩,
   ⟨5,[0,1,5,1983]⟩,
   ⟨5,[0,1,11,15,36]⟩,
   ⟨2,[0,9,62,80]⟩,
   ⟨6,[0,1,146,165]⟩,
   ⟨5,[0,12,14,513]⟩,
   ⟨2,[0,2,37,158]⟩,
   ⟨2,[0,5,2323]⟩,
   ⟨6,[0,1,72,191]⟩,
   ⟨5,[0,1,24,712]⟩,
   ⟨6,[0,1,2,4,9,28]⟩,
   ⟨2,[0,2,2400]⟩,
   ⟨2,[0,2,2563]⟩,
   ⟨2,[0,2,7,1473]⟩,
   ⟨6,[0,1,6,865]⟩,
   ⟨6,[0,1,87,120]⟩,
   ⟨2,[0,3,74,242]⟩,
   ⟨13,[0,1,7,967]⟩,
   ⟨5,[0,1,2444]⟩,
   ⟨34,[0,1,2,3,4,5,8]⟩,
   ⟨3,[0,5,6,13,47]⟩,
   ⟨3,[0,1,10,1345]⟩,
   ⟨2,[0,141,916]⟩,
   ⟨2,[0,1,2550]⟩,
   ⟨2,[0,2,50,756]⟩,
   ⟨3,[0,2492]⟩,
   ⟨3,[0,1,2,3,6,126]⟩,
   ⟨6,[0,1,2,3,4,6,48]⟩,
   ⟨2,[0,2871]⟩,
   ⟨3,[0,1,1839]⟩,
   ⟨2,[0,2,4,47,74]⟩,
   ⟨7,[0,1,2,8,385]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done2977 : Prefix digit 2977 :=
  extend_run done2929 tests2977 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3025 : List Test :=
  [⟨29,[0,1,2,4,5,28]⟩,
   ⟨19,[0,1,2,3,5,8]⟩,
   ⟨14,[0,1,4,7,500]⟩,
   ⟨5,[0,3,2535]⟩,
   ⟨3,[0,1,2,4,623]⟩,
   ⟨5,[0,1,2485]⟩,
   ⟨2,[0,2,109,118]⟩,
   ⟨2,[0,1,2,20,845]⟩,
   ⟨23,[0,1,2,3,4,5,12]⟩,
   ⟨2,[0,3,5,8,347]⟩,
   ⟨14,[0,1,2,7,14,132]⟩,
   ⟨3,[0,1,2,1906]⟩,
   ⟨2,[0,1,23,321]⟩,
   ⟨47,[0,1,2,3,4,7]⟩,
   ⟨2,[0,1,2,61,196]⟩,
   ⟨5,[0,1,2589]⟩,
   ⟨5,[0,1,4]⟩,
   ⟨21,[0,1,2,6,43]⟩,
   ⟨10,[0,1,5,21,28]⟩,
   ⟨3,[0,5,11,19,21]⟩,
   ⟨5,[0,1,54,471]⟩,
   ⟨10,[0,1,1699]⟩,
   ⟨7,[0,1,2,4,1083]⟩,
   ⟨10,[0,1,2,1863]⟩,
   ⟨5,[0,1,1846]⟩,
   ⟨7,[0,1,2054]⟩,
   ⟨2,[0,1,2,5,1606]⟩,
   ⟨5,[0,4,2474]⟩,
   ⟨2,[0,4,2280]⟩,
   ⟨6,[0,2,3,2160]⟩,
   ⟨3,[0,1,8,27,39]⟩,
   ⟨2,[0,1,2,7,793]⟩,
   ⟨5,[0,3,2574]⟩,
   ⟨5,[0,3,17,163]⟩,
   ⟨13,[0,1,2,3,4,7,18]⟩,
   ⟨3,[0,2,3,4,240]⟩,
   ⟨17,[0,1,2,807]⟩,
   ⟨11,[0,1,5,1700]⟩,
   ⟨3,[0,1,10,1026]⟩,
   ⟨3,[0,2699]⟩,
   ⟨14,[0,1,2,4,430]⟩,
   ⟨3,[0,2701]⟩,
   ⟨2,[0,61,1187]⟩,
   ⟨10,[0,2,3,19,361]⟩,
   ⟨10,[0,1,44,107]⟩,
   ⟨7,[0,2,11,1663]⟩,
   ⟨3,[0,1,3,5,6,62]⟩,
   ⟨2,[0,5,94,296]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3025 : Prefix digit 3025 :=
  extend_run done2977 tests3025 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3073 : List Test :=
  [⟨2,[0,2832]⟩,
   ⟨3,[0,4,5,1218]⟩,
   ⟨5,[0,3,45,339]⟩,
   ⟨17,[0,1,3,5,299]⟩,
   ⟨11,[0,2,3,285]⟩,
   ⟨7,[0,2,12,304]⟩,
   ⟨5,[0,1,130,675]⟩,
   ⟨3,[0,1,3,2355]⟩,
   ⟨2,[0,11,19,369]⟩,
   ⟨10,[0,1,2,3,4,193]⟩,
   ⟨2,[0,2839]⟩,
   ⟨3,[0,2,4,34,81]⟩,
   ⟨3,[0,1,2776]⟩,
   ⟨2,[0,8,121,154]⟩,
   ⟨3,[0,2588]⟩,
   ⟨2,[0,2939]⟩,
   ⟨2,[0,5,1476]⟩,
   ⟨6,[0,2,34,109]⟩,
   ⟨2,[0,2,5,11,12,20]⟩,
   ⟨3,[0,2,11,44,45]⟩,
   ⟨22,[0,1,2,3,5,85]⟩,
   ⟨2,[0,1,2,1945]⟩,
   ⟨17,[0,1,2219]⟩,
   ⟨11,[0,1,2,1350]⟩,
   ⟨5,[0,8,2359]⟩,
   ⟨17,[0,1,2,4,5,21,23]⟩,
   ⟨2,[0,1,3,1457]⟩,
   ⟨2,[0,6,91,283]⟩,
   ⟨2,[0,2951]⟩,
   ⟨22,[0,1,2,3,5,63]⟩,
   ⟨17,[0,1,2,2083]⟩,
   ⟨3,[0,1,55,1136]⟩,
   ⟨3,[0,1,19,1683]⟩,
   ⟨2,[0,1,2,4,9,28]⟩,
   ⟨2,[0,1,104,573]⟩,
   ⟨2,[0,1,7,16,343]⟩,
   ⟨3,[0,4,1977]⟩,
   ⟨5,[0,1,2532]⟩,
   ⟨2,[0,1,2,5,19,106]⟩,
   ⟨31,[0,1,2,3,5,108]⟩,
   ⟨3,[0,5,11,14,41]⟩,
   ⟨2,[0,11,2036]⟩,
   ⟨2,[0,1,1662]⟩,
   ⟨29,[0,1,3,5,505]⟩,
   ⟨2,[0,2,6,2004]⟩,
   ⟨2,[0,2865]⟩,
   ⟨7,[0,2,215,375]⟩,
   ⟨5,[0,1,12,27,38]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3073 : Prefix digit 3073 :=
  extend_run done3025 tests3073 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3121 : List Test :=
  [⟨3,[0,2,1968]⟩,
   ⟨5,[0,1,10,1244]⟩,
   ⟨13,[0,1,2,3,4,31]⟩,
   ⟨3,[0,189,295]⟩,
   ⟨3,[0,2652]⟩,
   ⟨3,[0,1,2,4,5,42]⟩,
   ⟨5,[0,3,4,1855]⟩,
   ⟨3,[0,2,10,1623]⟩,
   ⟨6,[0,1,2,3,4,396]⟩,
   ⟨6,[0,1,2,3,23,68]⟩,
   ⟨5,[0,1,3,7,170]⟩,
   ⟨3,[0,1,3,2449]⟩,
   ⟨2,[0,4,112,409]⟩,
   ⟨7,[0,2,21,431]⟩,
   ⟨3,[0,19,1406]⟩,
   ⟨3,[0,2,2465]⟩,
   ⟨3,[0,2787]⟩,
   ⟨5,[0,3,4,800]⟩,
   ⟨10,[0,1,2,3,4,5,121]⟩,
   ⟨2,[0,21,1877]⟩,
   ⟨2,[0,6,46,401]⟩,
   ⟨5,[0,1,3,4,592]⟩,
   ⟨2,[0,88,1208]⟩,
   ⟨2,[0,2,17,1392]⟩,
   ⟨17,[0,1,2,3,4,5,89]⟩,
   ⟨2,[0,35,54,56]⟩,
   ⟨11,[0,1,2,6,43]⟩,
   ⟨2,[0,2,3,5,11,30]⟩,
   ⟨3,[0,2,29,75]⟩,
   ⟨2,[0,7,2500]⟩,
   ⟨2,[0,2,2641]⟩,
   ⟨3,[0,1,4,2364]⟩,
   ⟨6,[0,1,3,1965]⟩,
   ⟨2,[0,1,3,101,114]⟩,
   ⟨5,[0,83,1565]⟩,
   ⟨10,[0,1,3,11,13,38]⟩,
   ⟨3,[0,1,2,9,909]⟩,
   ⟨2,[0,1,11,1800]⟩,
   ⟨5,[0,1,3,18,524]⟩,
   ⟨23,[0,1,2,3,4,6]⟩,
   ⟨23,[0,1,2,12,139]⟩,
   ⟨17,[0,1,2,3,5,15,22]⟩,
   ⟨3,[0,2,19,1088]⟩,
   ⟨2,[0,4,35]⟩,
   ⟨2,[0,2,16,444]⟩,
   ⟨10,[0,2,4,8,1134]⟩,
   ⟨2,[0,3,2272]⟩,
   ⟨5,[0,358,902]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3121 : Prefix digit 3121 :=
  extend_run done3073 tests3121 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3169 : List Test :=
  [⟨5,[0,1,3,4,5,55]⟩,
   ⟨2,[0,7,34,857]⟩,
   ⟨15,[0,1,3,4,343]⟩,
   ⟨2,[0,1,2,1642]⟩,
   ⟨2,[0,1,18,22,248]⟩,
   ⟨5,[0,1,4,1550]⟩,
   ⟨2,[0,2,3,5,13,122]⟩,
   ⟨5,[0,3,2742]⟩,
   ⟨2,[0,1,2768]⟩,
   ⟨2,[0,1,5,2373]⟩,
   ⟨3,[0,13,1709]⟩,
   ⟨6,[0,2,9,19,120]⟩,
   ⟨5,[0,10,2438]⟩,
   ⟨3,[0,3,4,5,463]⟩,
   ⟨2,[0,9,2457]⟩,
   ⟨15,[0,1,2658]⟩,
   ⟨2,[0,3041]⟩,
   ⟨5,[0,1,33,829]⟩,
   ⟨5,[0,1,33,164]⟩,
   ⟨2,[0,103,1273]⟩,
   ⟨7,[0,22,2186]⟩,
   ⟨7,[0,1,2,8,1091]⟩,
   ⟨3,[0,1,5,2397]⟩,
   ⟨7,[0,2,2820]⟩,
   ⟨3,[0,1,4,2443]⟩,
   ⟨7,[0,2,148,746]⟩,
   ⟨2,[0,2,213,359]⟩,
   ⟨17,[0,1,2,3,5,108]⟩,
   ⟨2,[0,1,18,684]⟩,
   ⟨2,[0,1,2,4,2015]⟩,
   ⟨6,[0,2,48,763]⟩,
   ⟨2,[0,20,2059]⟩,
   ⟨5,[0,1,7,30,138]⟩,
   ⟨7,[0,1,2,2316]⟩,
   ⟨22,[0,1,2,3,284]⟩,
   ⟨2,[0,1,4,2484]⟩,
   ⟨19,[0,1,2,3,60]⟩,
   ⟨2,[0,3,18,29,121]⟩,
   ⟨17,[0,1,2,3,4,29]⟩,
   ⟨2,[0,1,2,3,22,50]⟩,
   ⟨33,[0,1,2,3,1097]⟩,
   ⟨19,[0,1,2,4,6,28]⟩,
   ⟨5,[0,1,2277]⟩,
   ⟨6,[0,1,5,8,26]⟩,
   ⟨2,[0,24,2213]⟩,
   ⟨5,[0,7,2628]⟩,
   ⟨17,[0,1,2,3,4,396]⟩,
   ⟨5,[0,8,42,838]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3169 : Prefix digit 3169 :=
  extend_run done3121 tests3169 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3217 : List Test :=
  [⟨3,[0,1,2,2675]⟩,
   ⟨2,[0,11,114,260]⟩,
   ⟨2,[0,3087]⟩,
   ⟨3,[0,1,2926]⟩,
   ⟨7,[0,2,2860]⟩,
   ⟨5,[0,1,2722]⟩,
   ⟨2,[0,4,5,1910]⟩,
   ⟨3,[0,5,45,511]⟩,
   ⟨7,[0,3,5,2251]⟩,
   ⟨3,[0,1,2,7,16,360]⟩,
   ⟨3,[0,1,2778]⟩,
   ⟨5,[0,1,6,10,129]⟩,
   ⟨2,[0,1,2846]⟩,
   ⟨6,[0,1,2,3,4,61]⟩,
   ⟨6,[0,1,2,2687]⟩,
   ⟨2,[0,1,4,15,392]⟩,
   ⟨2,[0,1,3,4,43,163]⟩,
   ⟨3,[0,3,110,129]⟩,
   ⟨2,[0,158,1520]⟩,
   ⟨17,[0,1,3,67,429]⟩,
   ⟨5,[0,3,101,126]⟩,
   ⟨3,[0,2,3,4,5,13,26]⟩,
   ⟨3,[0,11,1131]⟩,
   ⟨3,[0,12,57]⟩,
   ⟨2,[0,2,10,1931]⟩,
   ⟨3,[0,1,4,9,1080]⟩,
   ⟨2,[0,5,9,1878]⟩,
   ⟨47,[0,1,2,3,4,17,39]⟩,
   ⟨10,[0,1,2,2194]⟩,
   ⟨7,[0,1,2,3,4,1024]⟩,
   ⟨2,[0,671,811]⟩,
   ⟨10,[0,1,2,15,33,49]⟩,
   ⟨2,[0,6,2552]⟩,
   ⟨2,[0,60,1974]⟩,
   ⟨11,[0,3,2597]⟩,
   ⟨12,[0,1,2,153,505]⟩,
   ⟨3,[0,20,1498]⟩,
   ⟨5,[0,3122]⟩,
   ⟨11,[0,1,2,3,1547]⟩,
   ⟨2,[0,1,33,1871]⟩,
   ⟨2,[0,1,3,4,5,411]⟩,
   ⟨5,[0,3128]⟩,
   ⟨10,[0,1,3,6,685]⟩,
   ⟨3,[0,1,6,1447]⟩,
   ⟨2,[0,2,4,11,16,23]⟩,
   ⟨3,[0,2579]⟩,
   ⟨2,[0,1,2,43,430]⟩,
   ⟨2,[0,3132]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3217 : Prefix digit 3217 :=
  extend_run done3169 tests3217 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3265 : List Test :=
  [⟨5,[0,1,3,2358]⟩,
   ⟨2,[0,1,11,16,815]⟩,
   ⟨2,[0,3037]⟩,
   ⟨14,[0,1,2,4,5,257]⟩,
   ⟨10,[0,1,3,2530]⟩,
   ⟨2,[0,1,2,18,1314]⟩,
   ⟨2,[0,2,2907]⟩,
   ⟨2,[0,40,2167]⟩,
   ⟨3,[0,2610]⟩,
   ⟨14,[0,1,2,4,55,125]⟩,
   ⟨3,[0,8,2362]⟩,
   ⟨2,[0,28,2116]⟩,
   ⟨2,[0,1,3,4,39,246]⟩,
   ⟨6,[0,1,2,3,33,227]⟩,
   ⟨2,[0,5,11,477]⟩,
   ⟨5,[0,5,8,69,111]⟩,
   ⟨5,[0,1,11,477]⟩,
   ⟨2,[0,1,3,6,1978]⟩,
   ⟨2,[0,1,2897]⟩,
   ⟨3,[0,2,3,14,27]⟩,
   ⟨3,[0,3,240,431]⟩,
   ⟨2,[0,1,2,3,4,820]⟩,
   ⟨5,[0,1,14,2069]⟩,
   ⟨10,[0,1,3,4,5,37]⟩,
   ⟨13,[0,1,2,3,284]⟩,
   ⟨13,[0,1,2,3,20,112]⟩,
   ⟨3,[0,1,2,25,1524]⟩,
   ⟨3,[0,2646]⟩,
   ⟨3,[0,3,6,1925]⟩,
   ⟨2,[0,1,3,11,1515]⟩,
   ⟨3,[0,25,1973]⟩,
   ⟨2,[0,1,7,2357]⟩,
   ⟨3,[0,2779]⟩,
   ⟨13,[0,1,2,9,1487]⟩,
   ⟨2,[0,7,2626]⟩,
   ⟨23,[0,1,2,3,4,396]⟩,
   ⟨5,[0,1,2925]⟩,
   ⟨5,[0,3,2568]⟩,
   ⟨11,[0,1,7,25,729]⟩,
   ⟨6,[0,2,4,5,917]⟩,
   ⟨5,[0,24,2426]⟩,
   ⟨3,[0,1,2,2811]⟩,
   ⟨14,[0,1,2,4,20,151]⟩,
   ⟨3,[0,1,2884]⟩,
   ⟨2,[0,1,2,2687]⟩,
   ⟨2,[0,304,1193]⟩,
   ⟨3,[0,18,2163]⟩,
   ⟨3,[0,1,3,13,22,193]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3265 : Prefix digit 3265 :=
  extend_run done3217 tests3265 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3313 : List Test :=
  [⟨11,[0,12,2640]⟩,
   ⟨2,[0,1,2948]⟩,
   ⟨5,[0,1,4,2683]⟩,
   ⟨3,[0,154,974]⟩,
   ⟨3,[0,1,3,39,813]⟩,
   ⟨2,[0,1,2,3,4,5,7,37]⟩,
   ⟨5,[0,1,5,2663]⟩,
   ⟨13,[0,1,2,3,4,17,39]⟩,
   ⟨3,[0,4,10,1686]⟩,
   ⟨23,[0,1,2,3,5,170]⟩,
   ⟨31,[0,2,2987]⟩,
   ⟨17,[0,1,2,3,1396]⟩,
   ⟨2,[0,2,43,1816]⟩,
   ⟨3,[0,12,2350]⟩,
   ⟨2,[0,67,1935]⟩,
   ⟨34,[0,1,2,4,751]⟩,
   ⟨11,[0,1,6,19,753]⟩,
   ⟨5,[0,18,2566]⟩,
   ⟨13,[0,1,2,3,4,511]⟩,
   ⟨11,[0,2,22,2098]⟩,
   ⟨5,[0,5,76,1205]⟩,
   ⟨5,[0,3,6,2055]⟩,
   ⟨7,[0,2,7,176,187]⟩,
   ⟨5,[0,1,3080]⟩,
   ⟨6,[0,2,3,10,984]⟩,
   ⟨2,[0,6,2719]⟩,
   ⟨2,[0,1,3,12,44,47]⟩,
   ⟨17,[0,1,2,5,20,99]⟩,
   ⟨11,[0,1,2,5,8,38]⟩,
   ⟨17,[0,1,2,4,5,48]⟩,
   ⟨2,[0,1,3,5,7,940]⟩,
   ⟨17,[0,1,2,3,4,7,48]⟩,
   ⟨7,[0,2,19,1189]⟩,
   ⟨5,[0,1,3092]⟩,
   ⟨7,[0,1,2,5,22,64]⟩,
   ⟨2,[0,5,20,1881]⟩,
   ⟨2,[0,1,5,61,475]⟩,
   ⟨5,[0,47,2302]⟩,
   ⟨5,[0,1,12,1376]⟩,
   ⟨13,[0,1,2,3,901]⟩,
   ⟨10,[0,1,3,50,493]⟩,
   ⟨3,[0,4,124,179]⟩,
   ⟨23,[0,1,3,4,5,199]⟩,
   ⟨3,[0,90,1412]⟩,
   ⟨7,[0,2,239,1098]⟩,
   ⟨2,[0,1,2,5,6,99]⟩,
   ⟨2,[0,2,3,2743]⟩,
   ⟨2,[0,1,15,1530]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3313 : Prefix digit 3313 :=
  extend_run done3265 tests3313 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3361 : List Test :=
  [⟨2,[0,1,16,83,276]⟩,
   ⟨2,[0,1,2,3,4,820]⟩,
   ⟨17,[0,1,291,669]⟩,
   ⟨23,[0,1,34,1703]⟩,
   ⟨3,[0,588,747]⟩,
   ⟨3,[0,1,675,772]⟩,
   ⟨19,[0,2,5,2638]⟩,
   ⟨6,[0,1,5,2734]⟩,
   ⟨2,[0,1,3,5,9,18,57]⟩,
   ⟨5,[0,1,300,801]⟩,
   ⟨6,[0,1,47,2032]⟩,
   ⟨3,[0,1,2960]⟩,
   ⟨2,[0,1,2,3,1056]⟩,
   ⟨7,[0,1,2,3,4,7,8,16]⟩,
   ⟨2,[0,20,2632]⟩,
   ⟨3,[0,1,16,63,395]⟩,
   ⟨11,[0,1,131,661]⟩,
   ⟨3,[0,1,3126]⟩,
   ⟨2,[0,1,2695]⟩,
   ⟨3,[0,3095]⟩,
   ⟨3,[0,1,7,2688]⟩,
   ⟨3,[0,310,906]⟩,
   ⟨3,[0,1,4,14,1832]⟩,
   ⟨23,[0,1,2,3,4,1123]⟩,
   ⟨2,[0,1,35,1885]⟩,
   ⟨2,[0,3263]⟩,
   ⟨2,[0,1,7,1610]⟩,
   ⟨2,[0,1,86,1499]⟩,
   ⟨2,[0,2,2973]⟩,
   ⟨2,[0,15,2583]⟩,
   ⟨6,[0,1,2,3,2428]⟩,
   ⟨2,[0,25,2441]⟩,
   ⟨13,[0,2,7,15,87]⟩,
   ⟨2,[0,2,3,2796]⟩,
   ⟨2,[0,1,3,19,839]⟩,
   ⟨6,[0,1,2,3,4,1942]⟩,
   ⟨3,[0,2,1847]⟩,
   ⟨41,[0,1,2,3,4,5,7,37]⟩,
   ⟨7,[0,1,2,42,1647]⟩,
   ⟨31,[0,1,2,3,4,5,7]⟩,
   ⟨2,[0,41,121,243]⟩,
   ⟨2,[0,1,28,2128]⟩,
   ⟨2,[0,55,2384]⟩,
   ⟨3,[0,1,3,2877]⟩,
   ⟨5,[0,1,2805]⟩,
   ⟨3,[0,3,2073]⟩,
   ⟨3,[0,1,447,702]⟩,
   ⟨5,[0,1,4,14]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3361 : Prefix digit 3361 :=
  extend_run done3313 tests3361 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3409 : List Test :=
  [⟨2,[0,134,2092]⟩,
   ⟨7,[0,1,2,6,2208]⟩,
   ⟨17,[0,1,2,3,5,170]⟩,
   ⟨5,[0,1,4,7,216]⟩,
   ⟨53,[0,1,2,3,4,22,27]⟩,
   ⟨2,[0,1,11,42,592]⟩,
   ⟨2,[0,52,2237]⟩,
   ⟨17,[0,1,2,3,4,1504]⟩,
   ⟨5,[0,1,384,984]⟩,
   ⟨3,[0,1,90,1932]⟩,
   ⟨2,[0,1,5,2450]⟩,
   ⟨7,[0,1,5,6,18,63]⟩,
   ⟨5,[0,1,4,7,31,48]⟩,
   ⟨3,[0,1,3,8,62,238]⟩,
   ⟨3,[0,2,3,4,5,327]⟩,
   ⟨2,[0,1,6,8,286]⟩,
   ⟨19,[0,2,478,978]⟩,
   ⟨10,[0,1,3,4,1731]⟩,
   ⟨3,[0,1,3,5,6,29,34]⟩,
   ⟨2,[0,1,8,28,32,49]⟩,
   ⟨2,[0,2,3,17,1593]⟩,
   ⟨15,[0,1,3,12,1512]⟩,
   ⟨34,[0,1,2,3,4,7,48]⟩,
   ⟨2,[0,1,117,1862]⟩,
   ⟨2,[0,3297]⟩,
   ⟨3,[0,15,2308]⟩,
   ⟨3,[0,1,44,87,158]⟩,
   ⟨13,[0,1,3,4,9]⟩,
   ⟨11,[0,1,2,3,2019]⟩,
   ⟨3,[0,2,3,4,5,14]⟩,
   ⟨5,[0,1,3,4,5,199]⟩,
   ⟨2,[0,1,3109]⟩,
   ⟨2,[0,1,331,1453]⟩,
   ⟨10,[0,1,2,5,2543]⟩,
   ⟨7,[0,1,2,4,81]⟩,
   ⟨10,[0,1,3,11,32,82]⟩,
   ⟨2,[0,1,5,9,2068]⟩,
   ⟨13,[0,1,12,16,25,42]⟩,
   ⟨10,[0,1,2,3,4,5,493]⟩,
   ⟨2,[0,881,1033]⟩,
   ⟨23,[0,1,3,5,9,18,57]⟩,
   ⟨7,[0,1,3016]⟩,
   ⟨17,[0,1,4,2693]⟩,
   ⟨2,[0,1,4,29,1714]⟩,
   ⟨6,[0,1,2,3,4,7,8,16]⟩,
   ⟨2,[0,2,4,6]⟩,
   ⟨2,[0,2,3,4,27,129]⟩,
   ⟨3,[0,2,32,1828]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3409 : Prefix digit 3409 :=
  extend_run done3361 tests3409 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3457 : List Test :=
  [⟨2,[0,1,16,63,395]⟩,
   ⟨13,[0,1,2,6,2215]⟩,
   ⟨2,[0,2,9,112,458]⟩,
   ⟨3,[0,1,5,55,1343]⟩,
   ⟨3,[0,4,7,44,500]⟩,
   ⟨3,[0,1,8,40,824]⟩,
   ⟨47,[0,1,2,3,4,9,21]⟩,
   ⟨2,[0,1,663,861]⟩,
   ⟨2,[0,30,2671]⟩,
   ⟨3,[0,6,36,161]⟩,
   ⟨10,[0,1,2,3,6,7,9,38]⟩,
   ⟨23,[0,1,3,9,1088]⟩,
   ⟨3,[0,2,3,4,9,13]⟩,
   ⟨3,[0,2,214,444]⟩,
   ⟨3,[0,1,48,1967]⟩,
   ⟨5,[0,1,3090]⟩,
   ⟨2,[0,3342]⟩,
   ⟨3,[0,1,2,9,10,1308]⟩,
   ⟨3,[0,8,92,314]⟩,
   ⟨2,[0,2,7,10,470]⟩,
   ⟨5,[0,3361]⟩,
   ⟨2,[0,5,32,75,106]⟩,
   ⟨11,[0,134,2286]⟩,
   ⟨17,[0,1,3,22,1135]⟩,
   ⟨5,[0,1,19,88,178]⟩,
   ⟨5,[0,6,22,2141]⟩,
   ⟨11,[0,1,2,11,1780]⟩,
   ⟨3,[0,3213]⟩,
   ⟨29,[0,1,2,3,4,5,34]⟩,
   ⟨11,[0,1,2,3,6,2065]⟩,
   ⟨3,[0,23,41,711]⟩,
   ⟨2,[0,1,225,1559]⟩,
   ⟨5,[0,1,22,2034]⟩,
   ⟨17,[0,1,2,5,34,65]⟩,
   ⟨3,[0,1,3,16,2187]⟩,
   ⟨5,[0,1,6,8,286]⟩,
   ⟨2,[0,1,3,6,2348]⟩,
   ⟨2,[0,1,2,27,2120]⟩,
   ⟨3,[0,1,21,2354]⟩,
   ⟨5,[0,1,3,7,10,66]⟩,
   ⟨2,[0,1,3,2735]⟩,
   ⟨5,[0,1,5,15,45,60]⟩,
   ⟨2,[0,1,525,1448]⟩,
   ⟨38,[0,1,2,3,4,5,17]⟩,
   ⟨3,[0,2,3017]⟩,
   ⟨2,[0,8,9,11,26,44]⟩,
   ⟨11,[0,2,3,8,980]⟩,
   ⟨7,[0,1,4]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3457 : Prefix digit 3457 :=
  extend_run done3409 tests3457 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3505 : List Test :=
  [⟨5,[0,1,38,2472]⟩,
   ⟨6,[0,1,3184]⟩,
   ⟨2,[0,15,2785]⟩,
   ⟨3,[0,1,7,117,585]⟩,
   ⟨21,[0,1,201,1064]⟩,
   ⟨5,[0,6,89,1660]⟩,
   ⟨5,[0,1,408,1356]⟩,
   ⟨6,[0,1,2,3,4,5,618]⟩,
   ⟨3,[0,2,4,10,794]⟩,
   ⟨19,[0,1,3,4,1190]⟩,
   ⟨2,[0,2,4,6,8,29,49]⟩,
   ⟨3,[0,33,2468]⟩,
   ⟨2,[0,208,2238]⟩,
   ⟨2,[0,3320]⟩,
   ⟨7,[0,3,3175]⟩,
   ⟨2,[0,1,11,2791]⟩,
   ⟨5,[0,1,24,1726]⟩,
   ⟨47,[0,1,2,3,5,15,18]⟩,
   ⟨3,[0,1,4,2971]⟩,
   ⟨26,[0,1,2,3,4,1646]⟩,
   ⟨2,[0,16,69,1031]⟩,
   ⟨2,[0,11,287,558]⟩,
   ⟨5,[0,1,4,20,34]⟩,
   ⟨3,[0,1,3,4,5,1666]⟩,
   ⟨2,[0,3331]⟩,
   ⟨3,[0,1,4]⟩,
   ⟨2,[0,13,72,1203]⟩,
   ⟨5,[0,1,6,99,817]⟩,
   ⟨7,[0,1,3169]⟩,
   ⟨6,[0,1,2,10,1622]⟩,
   ⟨2,[0,1,3089]⟩,
   ⟨5,[0,4,3149]⟩,
   ⟨2,[0,6,249,1297]⟩,
   ⟨5,[0,1,21,2564]⟩,
   ⟨2,[0,1,2,6,1145]⟩,
   ⟨2,[0,3,4,9,63,187]⟩,
   ⟨6,[0,1,111,1236]⟩,
   ⟨2,[0,1,2,3,5,30,155]⟩,
   ⟨3,[0,1,2,3,4,5,57]⟩,
   ⟨3,[0,8,140,923]⟩,
   ⟨5,[0,1,3,22,1135]⟩,
   ⟨6,[0,1,2,3032]⟩,
   ⟨2,[0,6,15,1579]⟩,
   ⟨43,[0,1,3,4,5,224]⟩,
   ⟨7,[0,1,2,11,1780]⟩,
   ⟨2,[0,7,22,2110]⟩,
   ⟨2,[0,2,3,14,65,141]⟩,
   ⟨19,[0,1,2,3,4,5,34]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3505 : Prefix digit 3505 :=
  extend_run done3457 tests3505 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3553 : List Test :=
  [⟨15,[0,1,3,11,18,312]⟩,
   ⟨14,[0,1,4,20,1509]⟩,
   ⟨2,[0,6,62,1737]⟩,
   ⟨2,[0,1,2,3144]⟩,
   ⟨3,[0,4,23,1844]⟩,
   ⟨2,[0,1,2,114,437]⟩,
   ⟨5,[0,1,51,1286]⟩,
   ⟨2,[0,1,3,35,1013]⟩,
   ⟨5,[0,1,6,176]⟩,
   ⟨2,[0,1,2,5,12,41]⟩,
   ⟨2,[0,4,8,2739]⟩,
   ⟨2,[0,2,18,1841]⟩,
   ⟨3,[0,1,11,409,423]⟩,
   ⟨5,[0,3,7,12,195]⟩,
   ⟨2,[0,1,6,14,27,210]⟩,
   ⟨6,[0,2,3,4,5,28,55]⟩,
   ⟨3,[0,1,2,30,2285]⟩,
   ⟨10,[0,1,2,3,4,5,8]⟩,
   ⟨2,[0,1,2,3,4,5,8,23]⟩,
   ⟨3,[0,1,3334]⟩,
   ⟨5,[0,1,4,11,24,835]⟩,
   ⟨12,[0,2,3,4,8,234]⟩,
   ⟨2,[0,3,2896]⟩,
   ⟨26,[0,1,2,3,4,21]⟩,
   ⟨2,[0,1,891,1108]⟩,
   ⟨7,[0,1,2,19,2473]⟩,
   ⟨2,[0,7,3046]⟩,
   ⟨3,[0,4,2562]⟩,
   ⟨5,[0,3467]⟩,
   ⟨10,[0,1,49,1902]⟩,
   ⟨3,[0,3319]⟩,
   ⟨17,[0,1,2,3,5,15,18]⟩,
   ⟨46,[0,1,2,3,4,7]⟩,
   ⟨2,[0,1,5,10,2460]⟩,
   ⟨5,[0,1,40,997]⟩,
   ⟨31,[0,1,2,4,5,49]⟩,
   ⟨38,[0,1,2,3,4,1646]⟩,
   ⟨2,[0,3,4]⟩,
   ⟨3,[0,1,3111]⟩,
   ⟨5,[0,1,41,1774]⟩,
   ⟨31,[0,1,2,3,7]⟩,
   ⟨17,[0,1,2,4,5,7,238]⟩,
   ⟨5,[0,1,3,495,620]⟩,
   ⟨3,[0,1,3369]⟩,
   ⟨7,[0,2,3,6,97,550]⟩,
   ⟨17,[0,1,2,56,294]⟩,
   ⟨2,[0,21,450,627]⟩,
   ⟨2,[0,403,2082]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3553 : Prefix digit 3553 :=
  extend_run done3505 tests3553 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3601 : List Test :=
  [⟨3,[0,4,290,833]⟩,
   ⟨3,[0,583,1140]⟩,
   ⟨17,[0,1,2,3,4,5,22]⟩,
   ⟨5,[0,18,3005]⟩,
   ⟨2,[0,1,4,5,2733]⟩,
   ⟨2,[0,1,2,3,5,30,155]⟩,
   ⟨3,[0,10,150,1337]⟩,
   ⟨3,[0,1,23,2823]⟩,
   ⟨7,[0,1,196,1012]⟩,
   ⟨5,[0,1,3311]⟩,
   ⟨3,[0,3205]⟩,
   ⟨7,[0,2,4,6]⟩,
   ⟨3,[0,1,2,4,5,12,17,63]⟩,
   ⟨3,[0,1,64,2000]⟩,
   ⟨15,[0,1,2,3,4,1946]⟩,
   ⟨14,[0,1,2,42,1254]⟩,
   ⟨5,[0,1,7,8,55,63]⟩,
   ⟨5,[0,7,3191]⟩,
   ⟨5,[0,154,2622]⟩,
   ⟨3,[0,1,3,4,2678]⟩,
   ⟨2,[0,1,3411]⟩,
   ⟨28,[0,1,2,5,8,173]⟩,
   ⟨7,[0,1,2,5,12,41]⟩,
   ⟨6,[0,1,3,5,15,1889]⟩,
   ⟨5,[0,1,23,2586]⟩,
   ⟨2,[0,1,4,7,2554]⟩,
   ⟨5,[0,3516]⟩,
   ⟨7,[0,2,3,72,1923]⟩,
   ⟨13,[0,1,6,156,189]⟩,
   ⟨23,[0,1,2,3,4,5,13,18]⟩,
   ⟨3,[0,2,7,441]⟩,
   ⟨2,[0,4,14,182,271]⟩,
   ⟨2,[0,1252,1721]⟩,
   ⟨6,[0,1,2,584,1311]⟩,
   ⟨11,[0,2,3,11,2565]⟩,
   ⟨2,[0,3,3327]⟩,
   ⟨19,[0,2,3,89,1891]⟩,
   ⟨13,[0,1,2,3,4,21]⟩,
   ⟨3,[0,1,3,47,1645]⟩,
   ⟨2,[0,1,3423]⟩,
   ⟨3,[0,1,2,4,12,799]⟩,
   ⟨11,[0,1,2,6,7,49,54]⟩,
   ⟨5,[0,4]⟩,
   ⟨2,[0,1,2,3,280,681]⟩,
   ⟨5,[0,12,686,870]⟩,
   ⟨2,[0,24,3025]⟩,
   ⟨2,[0,2,4,2758]⟩,
   ⟨10,[0,1,8,24,1799]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3601 : Prefix digit 3601 :=
  extend_run done3553 tests3601 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3649 : List Test :=
  [⟨2,[0,2,6,45,57,107]⟩,
   ⟨12,[0,2,3,4,2591]⟩,
   ⟨19,[0,1,2,3,4,1358]⟩,
   ⟨5,[0,1,10,13,2382]⟩,
   ⟨6,[0,1,6,84,1206]⟩,
   ⟨19,[0,1,2,2212]⟩,
   ⟨2,[0,1,250,1806]⟩,
   ⟨13,[0,2,3250]⟩,
   ⟨2,[0,1,2,603,1158]⟩,
   ⟨2,[0,1,2,3,4,8,100]⟩,
   ⟨2,[0,2,40,2725]⟩,
   ⟨7,[0,1,3232]⟩,
   ⟨3,[0,1,4,30,2392]⟩,
   ⟨2,[0,1,2,3212]⟩,
   ⟨2,[0,3559]⟩,
   ⟨6,[0,1,3463]⟩,
   ⟨7,[0,1,4,63,1943]⟩,
   ⟨2,[0,1,3349]⟩,
   ⟨2,[0,4,2516]⟩,
   ⟨2,[0,2,56,2088]⟩,
   ⟨2,[0,3,6,20,2226]⟩,
   ⟨6,[0,2,2974]⟩,
   ⟨2,[0,2,33,104,575]⟩,
   ⟨5,[0,3579]⟩,
   ⟨2,[0,7,3200]⟩,
   ⟨7,[0,1,3180]⟩,
   ⟨3,[0,1,3,40,2493]⟩,
   ⟨2,[0,1,3422]⟩,
   ⟨14,[0,1,4,2859]⟩,
   ⟨7,[0,3,17,315,574]⟩,
   ⟨13,[0,1,2,87,2342]⟩,
   ⟨46,[0,1,2,3,4,165]⟩,
   ⟨2,[0,1,10,38,1916]⟩,
   ⟨2,[0,13,132,1674]⟩,
   ⟨29,[0,1,2,3,51,336]⟩,
   ⟨11,[0,1,2,359,1867]⟩,
   ⟨2,[0,2,2975]⟩,
   ⟨3,[0,1,2,3329]⟩,
   ⟨2,[0,1,3389]⟩,
   ⟨2,[0,12,3140]⟩,
   ⟨19,[0,1,2,3,4,12,30]⟩,
   ⟨11,[0,2,3,276,803]⟩,
   ⟨3,[0,1,3507]⟩,
   ⟨5,[0,1,3,832,1029]⟩,
   ⟨2,[0,6,15,317,396]⟩,
   ⟨3,[0,2,3131]⟩,
   ⟨6,[0,2,7,2910]⟩,
   ⟨2,[0,1,2,4,13,1715]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3649 : Prefix digit 3649 :=
  extend_run done3601 tests3649 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3697 : List Test :=
  [⟨2,[0,2,4,96,270]⟩,
   ⟨3,[0,48,2572]⟩,
   ⟨11,[0,1,12,13,23,58]⟩,
   ⟨7,[0,1,11,2291]⟩,
   ⟨3,[0,5,240,1461]⟩,
   ⟨3,[0,93,2720]⟩,
   ⟨6,[0,6,3357]⟩,
   ⟨13,[0,2,150,2149]⟩,
   ⟨2,[0,1,3470]⟩,
   ⟨2,[0,52,3042]⟩,
   ⟨7,[0,1,2,2908]⟩,
   ⟨2,[0,2,3,11,2807]⟩,
   ⟨14,[0,1,2,4,5,1001]⟩,
   ⟨5,[0,3,40,2377]⟩,
   ⟨5,[0,1,3,4,12,14,54]⟩,
   ⟨3,[0,1,12,116,1365]⟩,
   ⟨3,[0,3515]⟩,
   ⟨5,[0,1,4,5,2387]⟩,
   ⟨5,[0,20,100,1999]⟩,
   ⟨3,[0,1,2,3,5,2205]⟩,
   ⟨22,[0,1,2,3,5,7,13,41]⟩,
   ⟨3,[0,1,2,4,39,2122]⟩,
   ⟨3,[0,1,5,3282]⟩,
   ⟨29,[0,1,2,6,7,501]⟩,
   ⟨2,[0,1,2,51,52,599]⟩,
   ⟨14,[0,1,3267]⟩,
   ⟨2,[0,2,69,2670]⟩,
   ⟨2,[0,2,10,448,833]⟩,
   ⟨5,[0,1,68,104,496]⟩,
   ⟨11,[0,4,8,32,2108]⟩,
   ⟨2,[0,896,2259]⟩,
   ⟨2,[0,1,14,345,1312]⟩,
   ⟨2,[0,6,3317]⟩,
   ⟨2,[0,3,3489]⟩,
   ⟨2,[0,5,3366]⟩,
   ⟨19,[0,2,4,785,1256]⟩,
   ⟨2,[0,1625,1755]⟩,
   ⟨2,[0,1,1066,2039]⟩,
   ⟨2,[0,2,3,418,1811]⟩,
   ⟨5,[0,3647]⟩,
   ⟨11,[0,1,10,2161]⟩,
   ⟨3,[0,3551]⟩,
   ⟨3,[0,2,3402]⟩,
   ⟨2,[0,3,4,112,2072]⟩,
   ⟨2,[0,1,2,2945]⟩,
   ⟨13,[0,1,17,29,1534]⟩,
   ⟨12,[0,1,2,6,43,2076]⟩,
   ⟨2,[0,6,115,2305]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3697 : Prefix digit 3697 :=
  extend_run done3649 tests3697 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3745 : List Test :=
  [⟨2,[0,2,7,29,2310]⟩,
   ⟨3,[0,1,2,3,3225]⟩,
   ⟨2,[0,1598,2048]⟩,
   ⟨2,[0,1,2,198,2198]⟩,
   ⟨13,[0,1,3,4,10,11,46]⟩,
   ⟨5,[0,1,3,5,12,1556]⟩,
   ⟨7,[0,1,2,2908]⟩,
   ⟨11,[0,1,2,3293]⟩,
   ⟨14,[0,1,2,4,5,1001]⟩,
   ⟨68,[0,1,2,3,4,1833]⟩,
   ⟨2,[0,3,198,2611]⟩,
   ⟨7,[0,3,5,3268]⟩,
   ⟨7,[0,1,2,3146]⟩,
   ⟨34,[0,1,2,3,4,5,12,13,15]⟩,
   ⟨6,[0,1,2,4,2988]⟩,
   ⟨11,[0,1,2,503,2145]⟩,
   ⟨31,[0,1,2,3,4,16,116]⟩,
   ⟨2,[0,1,18,2789]⟩,
   ⟨29,[0,1,2,3,4,5,30,91]⟩,
   ⟨13,[0,1,2,6,275,1010]⟩,
   ⟨2,[0,15,3343]⟩,
   ⟨3,[0,1,22,57,2124]⟩,
   ⟨2,[0,627,2612]⟩,
   ⟨3,[0,2,4,3193]⟩,
   ⟨31,[0,1,6,3204]⟩,
   ⟨3,[0,113,2101]⟩,
   ⟨3,[0,19,50,1456]⟩,
   ⟨3,[0,2,3,4,2812]⟩,
   ⟨7,[0,2,3592]⟩,
   ⟨2,[0,1,1072,2241]⟩,
   ⟨7,[0,1,2,7,18,62,73]⟩,
   ⟨2,[0,1,4,2353]⟩,
   ⟨2,[0,1,12,3147]⟩,
   ⟨3,[0,2,412,2225]⟩,
   ⟨14,[0,1,2,21,1763]⟩,
   ⟨2,[0,4,92,213,282]⟩,
   ⟨2,[0,1,3,5,10,17,24,98]⟩,
   ⟨3,[0,2,15,2271]⟩,
   ⟨3,[0,6,3359]⟩,
   ⟨7,[0,1,2,3508]⟩,
   ⟨2,[0,5,35,2934]⟩,
   ⟨29,[0,1,2,3,44,883]⟩,
   ⟨2,[0,6,25,82,1131]⟩,
   ⟨3,[0,5,8,3013]⟩,
   ⟨2,[0,1,79,2909]⟩,
   ⟨2,[0,1304,2295]⟩,
   ⟨7,[0,1,2,3,13,103,213]⟩,
   ⟨11,[0,1,2,5,33,342]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3745 : Prefix digit 3745 :=
  extend_run done3697 tests3745 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3793 : List Test :=
  [⟨5,[0,1,578,1980]⟩,
   ⟨41,[0,1,2,3,4,5,1751]⟩,
   ⟨2,[0,57,94,2060]⟩,
   ⟨43,[0,1,2,3,4,5,1584]⟩,
   ⟨6,[0,1,9,16,212,354]⟩,
   ⟨3,[0,1,2,7,17,2614]⟩,
   ⟨13,[0,1,2,6,48,1339]⟩,
   ⟨3,[0,2,5,382,1147]⟩,
   ⟨13,[0,1,2,3,4,16,116]⟩,
   ⟨2,[0,3,330,2495]⟩,
   ⟨3,[0,1,2,77,97,497]⟩,
   ⟨19,[0,1,2,3,5,2764]⟩,
   ⟨2,[0,2,3,4,6,47,166]⟩,
   ⟨7,[0,1,2,4,3286]⟩,
   ⟨34,[0,1,2,4,8,15,26,29]⟩,
   ⟨5,[0,1,130,2874]⟩,
   ⟨7,[0,1,3569]⟩,
   ⟨2,[0,2,152,2880]⟩,
   ⟨2,[0,3720]⟩,
   ⟨2,[0,4,7,3199]⟩,
   ⟨2,[0,3722]⟩,
   ⟨2,[0,72,541,1295]⟩,
   ⟨22,[0,2,4,23,2866]⟩,
   ⟨3,[0,3,4,10,2356]⟩,
   ⟨2,[0,1637,2369]⟩,
   ⟨5,[0,1,4,35,65,294]⟩,
   ⟨3,[0,1520,2107]⟩,
   ⟨3,[0,3613]⟩,
   ⟨2,[0,1,2,3,4,5,370]⟩,
   ⟨5,[0,4,103,2411]⟩,
   ⟨2,[0,10,46,157,577]⟩,
   ⟨11,[0,2,67,614,721]⟩,
   ⟨2,[0,2,3,4,7,263,358]⟩,
   ⟨5,[0,29,3394]⟩,
   ⟨11,[0,10,48,2872]⟩,
   ⟨17,[0,1,2,13,2089]⟩,
   ⟨2,[0,1,3,5,610,1521]⟩,
   ⟨43,[0,1,3,4,6,9,1243]⟩,
   ⟨6,[0,1,2,4,3106]⟩,
   ⟨2,[0,1,2,9,24,128,320]⟩,
   ⟨13,[0,3,3640]⟩,
   ⟨2,[0,1,2,26,324,446]⟩,
   ⟨3,[0,1,2,3,7,2840]⟩,
   ⟨3,[0,1,3,28,2731]⟩,
   ⟨3,[0,1,3,11,20,132,277]⟩,
   ⟨2,[0,17,52,2677]⟩,
   ⟨2,[0,6,27,2997]⟩,
   ⟨2,[0,1,3556]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3793 : Prefix digit 3793 :=
  extend_run done3745 tests3793 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3841 : List Test :=
  [⟨17,[0,1,2,8,2952]⟩,
   ⟨2,[0,1,2,18,3181]⟩,
   ⟨3,[0,1,2,77,2782]⟩,
   ⟨17,[0,4,5,262,1374]⟩,
   ⟨2,[0,2,5,940,1615]⟩,
   ⟨2,[0,3726]⟩,
   ⟨2,[0,1818,2227]⟩,
   ⟨2,[0,3772]⟩,
   ⟨5,[0,1,11,19,2580]⟩,
   ⟨5,[0,3,1212,1790]⟩,
   ⟨2,[0,2,3645]⟩,
   ⟨2,[0,1,3680]⟩,
   ⟨5,[0,3776]⟩,
   ⟨5,[0,1611,2630]⟩,
   ⟨11,[0,1,2,3430]⟩,
   ⟨2,[0,5,11,3233]⟩,
   ⟨19,[0,1,2,3,4,5,1470]⟩,
   ⟨2,[0,1,3686]⟩,
   ⟨2,[0,1,92,179,1011]⟩,
   ⟨6,[0,2,6,132,162,315]⟩,
   ⟨2,[0,1,981,2311]⟩,
   ⟨2,[0,1,302,2898]⟩,
   ⟨2,[0,5,89,335,888]⟩,
   ⟨6,[0,1,3,4,3275]⟩,
   ⟨2,[0,2,5,3070]⟩,
   ⟨3,[0,1,2,4,5,3156]⟩,
   ⟨2,[0,6,7,3380]⟩,
   ⟨14,[0,1,3653]⟩,
   ⟨5,[0,1,5,20,2848]⟩,
   ⟨13,[0,1,2,3,8,61,889]⟩,
   ⟨14,[0,1,5,7,230,250]⟩,
   ⟨11,[0,1,6,3567]⟩,
   ⟨2,[0,1,3341]⟩,
   ⟨7,[0,7,24,55,2191]⟩,
   ⟨17,[0,1,2,3,4,15,2383]⟩,
   ⟨11,[0,1,2,3,5,2967]⟩,
   ⟨2,[0,1,57,517,1613]⟩,
   ⟨5,[0,1,1480,1765]⟩,
   ⟨13,[0,1,2,4,3249]⟩,
   ⟨2,[0,1,3750]⟩,
   ⟨6,[0,1,2,133,2875]⟩,
   ⟨15,[0,1,2,5,22,2546]⟩,
   ⟨2,[0,10,39,499,933]⟩,
   ⟨13,[0,1,3,3451]⟩,
   ⟨5,[0,3805]⟩,
   ⟨2,[0,1,2,1076,2459]⟩,
   ⟨5,[0,1,181,1321]⟩,
   ⟨2,[0,3808]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3841 : Prefix digit 3841 :=
  extend_run done3793 tests3841 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3889 : List Test :=
  [⟨5,[0,3,4,3562]⟩,
   ⟨3,[0,2,3413]⟩,
   ⟨3,[0,1,2,7,665,1924]⟩,
   ⟨14,[0,1,2,3,4,6,13,1393]⟩,
   ⟨3,[0,1,5,155,226,263]⟩,
   ⟨2,[0,1,38,3312]⟩,
   ⟨6,[0,1,2,130,468,473]⟩,
   ⟨6,[0,3,4,20,2717]⟩,
   ⟨2,[0,16,62,165,834]⟩,
   ⟨2,[0,2,81,3248]⟩,
   ⟨15,[0,1,3,4,6,2433]⟩,
   ⟨2,[0,2,4,2650]⟩,
   ⟨5,[0,1,7,10,3124]⟩,
   ⟨3,[0,1,4,6,3420]⟩,
   ⟨3,[0,2,4,9,25,2510]⟩,
   ⟨2,[0,18,318,2537]⟩,
   ⟨11,[0,1,11,3517]⟩,
   ⟨7,[0,2,3678]⟩,
   ⟨3,[0,1,3,33,60,1302]⟩,
   ⟨3,[0,3778]⟩,
   ⟨19,[0,2,5,634,2121]⟩,
   ⟨2,[0,2,3,268,2421]⟩,
   ⟨3,[0,153,607,1019]⟩,
   ⟨6,[0,1,2,16,3141]⟩,
   ⟨2,[0,3811]⟩,
   ⟨5,[0,1,3663]⟩,
   ⟨3,[0,1,4,10,74]⟩,
   ⟨2,[0,1,2,3,11,13,2728]⟩,
   ⟨3,[0,1,6,8,21,209,604]⟩,
   ⟨5,[0,17,24,3203]⟩,
   ⟨5,[0,601,3227]⟩,
   ⟨2,[0,1,8,75,128,492]⟩,
   ⟨2,[0,2,4,14,77,1882]⟩,
   ⟨7,[0,21,1280,2157]⟩,
   ⟨2,[0,77,1394,1544]⟩,
   ⟨3,[0,3,5,29,2963]⟩,
   ⟨2,[0,3,4,25,3192]⟩,
   ⟨5,[0,7,50,3255]⟩,
   ⟨3,[0,3799]⟩,
   ⟨5,[0,730,3215]⟩,
   ⟨2,[0,1,3812]⟩,
   ⟨3,[0,1,9,910,1801]⟩,
   ⟨3,[0,1,2,3,4,2906]⟩,
   ⟨2,[0,1,48,1160,1638]⟩,
   ⟨2,[0,2,3,4,8,22,2332]⟩,
   ⟨2,[0,2,12,13,57,1701]⟩,
   ⟨2,[0,5,1691,2266]⟩,
   ⟨2,[0,1,8,1028,2452]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3889 : Prefix digit 3889 :=
  extend_run done3841 tests3889 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3937 : List Test :=
  [⟨17,[0,1,2,5,74,2242]⟩,
   ⟨23,[0,1,4,10,614,1068]⟩,
   ⟨3,[0,2,14,802,1090]⟩,
   ⟨11,[0,1,2,16,3141]⟩,
   ⟨2,[0,37,3561]⟩,
   ⟨5,[0,1,8,40,3049]⟩,
   ⟨7,[0,1,2,25,30,2131]⟩,
   ⟨17,[0,1,2,10,3071]⟩,
   ⟨2,[0,2,3,37,272,838]⟩,
   ⟨7,[0,2158,2749]⟩,
   ⟨2,[0,1,17,1354,1708]⟩,
   ⟨3,[0,2,3,3597]⟩,
   ⟨2,[0,1,3804]⟩,
   ⟨3,[0,1,3,74,2984]⟩,
   ⟨2,[0,1,2,159,3208]⟩,
   ⟨5,[0,1679,2989]⟩,
   ⟨3,[0,4,39,55,1785]⟩,
   ⟨17,[0,1,2,3,4,7,11]⟩,
   ⟨13,[0,1,2,3,4,7,2448]⟩,
   ⟨6,[0,1,1207,2692]⟩,
   ⟨2,[0,7,139,153,1894]⟩,
   ⟨5,[0,4,6,3412]⟩,
   ⟨14,[0,2,5,6,21,210,486]⟩,
   ⟨6,[0,2,4,3717]⟩,
   ⟨5,[0,1,3,13,67,628]⟩,
   ⟨2,[0,5,7,1063,2314]⟩,
   ⟨3,[0,3,3762]⟩,
   ⟨7,[0,1,4,7,150,235,402]⟩,
   ⟨2,[0,1,2,3,4,8,62,653]⟩,
   ⟨5,[0,1,3,7,78,80,258]⟩,
   ⟨3,[0,2,30,3310]⟩,
   ⟨5,[0,1,269,2479]⟩,
   ⟨2,[0,6,3766]⟩,
   ⟨13,[0,1,3861]⟩,
   ⟨19,[0,2,8,37,43,625]⟩,
   ⟨17,[0,3909]⟩,
   ⟨2,[0,1,8,10,17,56,1580]⟩,
   ⟨10,[0,1,6,3702]⟩,
   ⟨3,[0,11,14,150,2179]⟩,
   ⟨2,[0,1,5,11,27,3039]⟩,
   ⟨2,[0,1,10,548,2899]⟩,
   ⟨2,[0,1,3,6,37,3083]⟩,
   ⟨22,[0,1,7,573,2497]⟩,
   ⟨11,[0,9,894,2968]⟩,
   ⟨6,[0,1,4,8,23,123,1822]⟩,
   ⟨5,[0,2299,2881]⟩,
   ⟨2,[0,9,15,177,2703]⟩,
   ⟨5,[0,1,3,4,3583]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3937 : Prefix digit 3937 :=
  extend_run done3889 tests3937 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests3985 : List Test :=
  [⟨2,[0,3902]⟩,
   ⟨2,[0,5,37,503,2184]⟩,
   ⟨14,[0,1,2,5,3576]⟩,
   ⟨5,[0,1,3418]⟩,
   ⟨2,[0,329,3485]⟩,
   ⟨11,[0,2,3872]⟩,
   ⟨2,[0,5,33,3571]⟩,
   ⟨5,[0,1,2199,2264]⟩,
   ⟨5,[0,1,554,3393]⟩,
   ⟨2,[0,1,6,105,3093]⟩,
   ⟨2,[0,1,21,1094,2623]⟩,
   ⟨3,[0,1,2,4,5,54,71]⟩,
   ⟨19,[0,2,8,260,2869]⟩,
   ⟨10,[0,1,300,985,1825]⟩,
   ⟨6,[0,2,3,99,3010]⟩,
   ⟨2,[0,2504,2856]⟩,
   ⟨3,[0,1,35,3534]⟩,
   ⟨3,[0,58,117,2918]⟩,
   ⟨11,[0,1,3,9,2913]⟩,
   ⟨3,[0,2,48,1234,1761]⟩,
   ⟨2,[0,1,3,4,8,363,2070]⟩,
   ⟨5,[0,3935]⟩,
   ⟨2,[0,1,3,13,257,2842]⟩,
   ⟨13,[0,1,2,10,636,2559]⟩,
   ⟨7,[0,12,993,2999]⟩,
   ⟨19,[0,1,4,5,153,2398]⟩,
   ⟨2,[0,129,1111,2279]⟩,
   ⟨5,[0,1,6,17,40,2927]⟩,
   ⟨3,[0,1,7,9,104,1360]⟩,
   ⟨2,[0,2,7,3792]⟩,
   ⟨13,[0,2,54,429,2399]⟩,
   ⟨6,[0,1,21,1094,2623]⟩,
   ⟨3,[0,2,3,4,10,26,2446]⟩,
   ⟨2,[0,1,4,9,3615]⟩,
   ⟨5,[0,1,5,16,25,3173]⟩,
   ⟨3,[0,1,12,3737]⟩,
   ⟨14,[0,1,5,8,14,3257]⟩,
   ⟨2,[0,11,3849]⟩,
   ⟨3,[0,2,6,14,130,2633]⟩,
   ⟨2,[0,1,3,3738]⟩,
   ⟨2,[0,9,11,21,63,2456]⟩,
   ⟨2,[0,1,9,3790]⟩,
   ⟨2,[0,4,22,827]⟩,
   ⟨10,[0,1,28,56,65,1744]⟩,
   ⟨19,[0,1,4,293,2936]⟩,
   ⟨6,[0,1,61,3709]⟩,
   ⟨2,[0,1,3934]⟩,
   ⟨2,[0,2,19,35,86,2378]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done3985 : Prefix digit 3985 :=
  extend_run done3937 tests3985 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4033 : List Test :=
  [⟨2,[0,5,11,145,3107]⟩,
   ⟨2,[0,1,2,3,1604,2710]⟩,
   ⟨2,[0,2,3,6,278,3074]⟩,
   ⟨5,[0,1,22,3727]⟩,
   ⟨13,[0,1,16,3810]⟩,
   ⟨13,[0,16,19,1505,2099]⟩,
   ⟨6,[0,2,3,12,23,364,1940]⟩,
   ⟨3,[0,2,3,4,3499]⟩,
   ⟨2,[0,1,2,13,24,43,2781]⟩,
   ⟨5,[0,1,9,134,3445]⟩,
   ⟨15,[0,2,553,3185]⟩,
   ⟨7,[0,46,965,3024]⟩,
   ⟨2,[0,1,4,61,1508,1732]⟩,
   ⟨3,[0,3958]⟩,
   ⟨3,[0,2,28,40,3284]⟩,
   ⟨3,[0,6,129,734,2298]⟩,
   ⟨3,[0,673,3585]⟩,
   ⟨2,[0,1,5,844,1082,1107]⟩,
   ⟨2,[0,2838,2857]⟩,
   ⟨7,[0,1,2,5,3588]⟩,
   ⟨11,[0,1,2,36,3735]⟩,
   ⟨2,[0,2434,3172]⟩,
   ⟨2,[0,5,7,34,319,2445]⟩,
   ⟨7,[0,1,2,868,2712]⟩,
   ⟨2,[0,63,3838]⟩,
   ⟨7,[0,1,2,32,3573]⟩,
   ⟨3,[0,1,50,151,2886]⟩,
   ⟨5,[0,1,4,6]⟩,
   ⟨2,[0,22,45,55,96,1687]⟩,
   ⟨6,[0,1,2,4,55,1435,1560]⟩,
   ⟨11,[0,1,2,3,98,2911]⟩,
   ⟨2,[0,1,2,3,3820]⟩,
   ⟨2,[0,16,1654,3019]⟩,
   ⟨13,[0,2,3972]⟩,
   ⟨2,[0,1,3,148,606,2202]⟩,
   ⟨19,[0,1,2,4,35,3009]⟩,
   ⟨2,[0,253,1789,2414]⟩,
   ⟨7,[0,5,9,589,2792]⟩,
   ⟨7,[0,1,12,1876,2488]⟩,
   ⟨2,[0,4,2607,2931]⟩,
   ⟨13,[0,2,10,33,1223,2329]⟩,
   ⟨6,[0,4,5,8,13,539,1886]⟩,
   ⟨2,[0,988,3693]⟩,
   ⟨2,[0,1,2,1474,3067]⟩,
   ⟨5,[0,1,3,4,10,3478]⟩,
   ⟨6,[0,1,2,4,5,45,3229]⟩,
   ⟨3,[0,3,8,74,677,1310]⟩,
   ⟨10,[0,1,3,5,383,3066]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4033 : Prefix digit 4033 :=
  extend_run done3985 tests4033 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4081 : List Test :=
  [⟨10,[0,1,3,4,10,3404]⟩,
   ⟨6,[0,1,2,5,13,20,220,679]⟩,
   ⟨13,[0,1,2,3,98,2911]⟩,
   ⟨5,[0,4018]⟩,
   ⟨6,[0,1,2,44,352,3145]⟩,
   ⟨5,[0,1,3987]⟩,
   ⟨13,[0,1,3,4,8,105,2986]⟩,
   ⟨11,[0,3,7,1854,3056]⟩,
   ⟨2,[0,2,13,417,3431]⟩,
   ⟨6,[0,2,63,173,3186]⟩,
   ⟨2,[0,46,2328,2769]⟩,
   ⟨3,[0,2,51,130,195,2119]⟩,
   ⟨6,[0,1,2,197,3681]⟩,
   ⟨3,[0,1,3,6,10,3370]⟩,
   ⟨21,[0,1,2,175,3634]⟩,
   ⟨3,[0,2,8,1293,2819]⟩,
   ⟨14,[0,1,2,4,24,3427]⟩,
   ⟨5,[0,1914,3599]⟩,
   ⟨3,[0,1,2,4,5,20,1458,1865]⟩,
   ⟨5,[0,3,1057,3381]⟩,
   ⟨5,[0,1,33,49,3533]⟩,
   ⟨3,[0,2,1110,1141,1857]⟩,
   ⟨2,[0,2243,3544]⟩,
   ⟨2,[0,1,309,3798]⟩,
   ⟨7,[0,1,2,4,66,508,1232]⟩,
   ⟨5,[0,1,4,3904]⟩,
   ⟨2,[0,1,3984]⟩,
   ⟨3,[0,1,48,1675,3027]⟩,
   ⟨17,[0,1,2,8,51,3386]⟩,
   ⟨5,[0,1,3,4,2381,2621]⟩,
   ⟨2,[0,1,3,5,658,3323]⟩,
   ⟨6,[0,1,18,2024,2962]⟩,
   ⟨2,[0,1,14,20,24,1181,1224]⟩,
   ⟨10,[0,1,1296,3472]⟩,
   ⟨2,[0,1,2,4,5,20,1458,1865]⟩,
   ⟨2,[0,9,37,3829]⟩,
   ⟨3,[0,41,3898]⟩,
   ⟨2,[0,2,20,30,3630]⟩,
   ⟨29,[0,1,3,4,3755]⟩,
   ⟨2,[0,2,18,25,3716]⟩,
   ⟨15,[0,1,60,688,3052]⟩,
   ⟨10,[0,1,3953]⟩,
   ⟨3,[0,5,75,3784]⟩,
   ⟨29,[0,1,2,10,24,34,1951]⟩,
   ⟨5,[0,1,30,2293,2336]⟩,
   ⟨2,[0,1,2,3,3917]⟩,
   ⟨5,[0,1,12,93,140,3153]⟩,
   ⟨3,[0,1,3,332,3646]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4081 : Prefix digit 4081 :=
  extend_run done4033 tests4081 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4129 : List Test :=
  [⟨2,[0,3,69,3854]⟩,
   ⟨2,[0,1,2,4005]⟩,
   ⟨2,[0,5,3997]⟩,
   ⟨2,[0,2,3,12,26,180,267,796]⟩,
   ⟨14,[0,1,2,20,1251,2998]⟩,
   ⟨6,[0,2,13,14,3842]⟩,
   ⟨3,[0,1661,3679]⟩,
   ⟨2,[0,4075]⟩,
   ⟨29,[0,1,2,5,60,3699]⟩,
   ⟨2,[0,1,2,3,4,15,34,3178]⟩,
   ⟨2,[0,11,4000]⟩,
   ⟨2,[0,1,2,26,1233,2525]⟩,
   ⟨5,[0,1,8,2154,3338]⟩,
   ⟨2,[0,1,1173,3725]⟩,
   ⟨5,[0,1,7,55,729,3104]⟩,
   ⟨2,[0,1,7,3963]⟩,
   ⟨10,[0,1,2,4028]⟩,
   ⟨3,[0,1,2,11,3954]⟩,
   ⟨2,[0,1,113,292,3550]⟩,
   ⟨23,[0,1,2,4,17,751,2593]⟩,
   ⟨11,[0,2,40,2220,2519]⟩,
   ⟨2,[0,1,3,3966]⟩,
   ⟨3,[0,1,3125,3165]⟩,
   ⟨3,[0,1,13,2824,2956]⟩,
   ⟨2,[0,11,18,3761]⟩,
   ⟨3,[0,1,6,75,96,329,2374]⟩,
   ⟨3,[0,3,4045]⟩,
   ⟨10,[0,1,3,4,7,3779]⟩,
   ⟨5,[0,532,3920]⟩,
   ⟨142,[0,1,2,4,17,751,2593]⟩,
   ⟨2,[0,1,2,17,3943]⟩,
   ⟨2,[0,18,234,1648,2625]⟩,
   ⟨6,[0,2,3,5,11,3643]⟩,
   ⟨11,[0,2,398,1075,3245]⟩,
   ⟨5,[0,1,3,4,5,148,3450]⟩,
   ⟨5,[0,1,3,797,3740]⟩,
   ⟨2,[0,1,2,3,59,399,523]⟩,
   ⟨11,[0,4,1915]⟩,
   ⟨3,[0,1,13,31,35,393,2379]⟩,
   ⟨5,[0,1,11,2560,2970]⟩,
   ⟨2,[0,4104]⟩,
   ⟨2,[0,270,1387,3438]⟩,
   ⟨6,[0,1,13,1042,1119,2545]⟩,
   ⟨2,[0,1,17,2732,3177]⟩,
   ⟨7,[0,11,4050]⟩,
   ⟨5,[0,1,9,2257,3490]⟩,
   ⟨2,[0,2,6,8,178,307,490]⟩,
   ⟨11,[0,1,3,5,7,11,88,3006]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4129 : Prefix digit 4129 :=
  extend_run done4081 tests4129 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4177 : List Test :=
  [⟨2,[0,1,3,3964]⟩,
   ⟨11,[0,2,8,10,648,3584]⟩,
   ⟨3,[0,1,156,1772,3340]⟩,
   ⟨3,[0,3,4,5,404,3628]⟩,
   ⟨3,[0,1,3,4,168,3637]⟩,
   ⟨19,[0,1,2,3,3951]⟩,
   ⟨3,[0,4095]⟩,
   ⟨26,[0,1,3,3964]⟩,
   ⟨3,[0,7,13,3975]⟩,
   ⟨2,[0,1,6,86,2313,2843]⟩,
   ⟨5,[0,80,4023]⟩,
   ⟨2,[0,4126]⟩,
   ⟨17,[0,1,2,19,115,3642]⟩,
   ⟨3,[0,47,1778,3557]⟩,
   ⟨10,[0,1,5,4054]⟩,
   ⟨3,[0,1,24,32,341,3458]⟩,
   ⟨34,[0,1,2,4,3998]⟩,
   ⟨10,[0,1,5,14,22,37,61,2837]⟩,
   ⟨10,[0,2,3,5,90,505,3384]⟩,
   ⟨3,[0,153,2001,3318]⟩,
   ⟨2,[0,4133]⟩,
   ⟨3,[0,1,3,4,48]⟩,
   ⟨2,[0,4,10,1502,3677]⟩,
   ⟨3,[0,2,6,24,112,3700]⟩,
   ⟨7,[0,1,3,5,6,22,852,3254]⟩,
   ⟨5,[0,1,5,22,651,3708]⟩,
   ⟨5,[0,3201,3618]⟩,
   ⟨3,[0,3,80,3995]⟩,
   ⟨6,[0,1,3,4,4043]⟩,
   ⟨5,[0,1,5,10,88,3853]⟩,
   ⟨3,[0,1,2,2969,3356]⟩,
   ⟨2,[0,1,8,4082]⟩,
   ⟨11,[0,199,4038]⟩,
   ⟨7,[0,6,8,170,3903]⟩,
   ⟨3,[0,3251,3524]⟩,
   ⟨2,[0,4,67,128,194,3385]⟩,
   ⟨21,[0,1,2,2367,3449]⟩,
   ⟨29,[0,1,2,3,4,3949]⟩,
   ⟨3,[0,20,313,723,3214]⟩,
   ⟨3,[0,1,2,20,3994]⟩,
   ⟨5,[0,1,28,2571,2937]⟩,
   ⟨13,[0,1,2,15,2216,3473]⟩,
   ⟨3,[0,17,110,409,3612]⟩,
   ⟨3,[0,2,3,1567,3694]⟩,
   ⟨29,[0,1,4,2123]⟩,
   ⟨3,[0,2320,2418,2615]⟩,
   ⟨2,[0,8,121,179,2058,2515]⟩,
   ⟨10,[0,1,3,4,9,4034]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4177 : Prefix digit 4177 :=
  extend_run done4129 tests4177 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4225 : List Test :=
  [⟨3,[0,1,3,4,17]⟩,
   ⟨2,[0,1,644,3982]⟩,
   ⟨7,[0,2,3,5,1266,3683]⟩,
   ⟨3,[0,3,5,8,236,3841]⟩,
   ⟨2,[0,2,62,4055]⟩,
   ⟨2,[0,4,16,4074]⟩,
   ⟨3,[0,1,586,1859,3580]⟩,
   ⟨11,[0,2,3289,3611]⟩,
   ⟨5,[0,18,884,3942]⟩,
   ⟨2,[0,9,553,3971]⟩,
   ⟨2,[0,3,332,4009]⟩,
   ⟨13,[0,1,4,1900,3815]⟩,
   ⟨6,[0,1,2,4,2234,3563]⟩,
   ⟨2,[0,23,120,2469,3266]⟩,
   ⟨3,[0,4167]⟩,
   ⟨3,[0,1,5,6,75,3923]⟩,
   ⟨7,[0,1,5,4114]⟩,
   ⟨7,[0,1,2,5,2061,3664]⟩,
   ⟨2,[0,4176]⟩,
   ⟨2,[0,1,3,4,4109]⟩,
   ⟨5,[0,1426,2685,3288]⟩,
   ⟨20,[0,1,3,11,19,406,3530]⟩,
   ⟨6,[0,1,4164]⟩,
   ⟨53,[0,1,2,3,4,5,2714,3038]⟩,
   ⟨3,[0,1,4,37,52,155,361,2503]⟩,
   ⟨3,[0,1,4183]⟩,
   ⟨3,[0,1,2,3398,3503]⟩,
   ⟨12,[0,1,5,14,219,993,1421,1444]⟩,
   ⟨2,[0,1,2,104,3076,3164]⟩,
   ⟨11,[0,1,2,16,24,1575,2979]⟩,
   ⟨2,[0,274,388,3918]⟩,
   ⟨2,[0,1,2873,3769]⟩,
   ⟨11,[0,2,6,4147]⟩,
   ⟨3,[0,2,4,138,1507,3502]⟩,
   ⟨5,[0,3,25,28,40,1305,3265]⟩,
   ⟨19,[0,1,3,10,3989]⟩,
   ⟨7,[0,1,2,3,4,19,22,386,3195]⟩,
   ⟨2,[0,7,8,1722,3868]⟩,
   ⟨3,[0,1,1258,3035,3102]⟩,
   ⟨3,[0,1,7,10,2409,3747]⟩,
   ⟨3,[0,11,689,1531,3460]⟩,
   ⟨3,[0,3,26,115,3858]⟩,
   ⟨6,[0,1,2,7,11,97,3961]⟩,
   ⟨28,[0,1,2,4,5,20,3945]⟩,
   ⟨5,[0,1,83,127,2218,3152]⟩,
   ⟨2,[0,1,3,379,4014]⟩,
   ⟨3,[0,2,4,7,1373,1927,2709]⟩,
   ⟨2,[0,3,20,4138]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4225 : Prefix digit 4225 :=
  extend_run done4177 tests4225 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4273 : List Test :=
  [⟨14,[0,1,2,4,5,20,3945]⟩,
   ⟨2,[0,1,3,4175]⟩,
   ⟨5,[0,3,15,2976,3745]⟩,
   ⟨12,[0,1,2,333,795,1021,2855]⟩,
   ⟨11,[0,4,3129,3866]⟩,
   ⟨3,[0,1,4,4186]⟩,
   ⟨3,[0,1,179,1838,3890]⟩,
   ⟨5,[0,1,3,6,846,3983]⟩,
   ⟨2,[0,47,1843,3952]⟩,
   ⟨5,[0,1,3570,3608]⟩,
   ⟨13,[0,1,2306,3944]⟩,
   ⟨2,[0,25,287,4065]⟩,
   ⟨3,[0,2,3,2642,3673]⟩,
   ⟨2,[0,1,2,3,10,95,3991]⟩,
   ⟨3,[0,1,4209]⟩,
   ⟨17,[0,1,9,23,2673,3306]⟩,
   ⟨5,[0,8,1483,2644,3403]⟩,
   ⟨2,[0,1,5,1634,4006]⟩,
   ⟨2,[0,2,3,5,15,17,520,3734]⟩,
   ⟨2,[0,1,3,1377,4061]⟩,
   ⟨2,[0,3468,3855]⟩,
   ⟨11,[0,58,1027,2649,3295]⟩,
   ⟨5,[0,1,3,4199]⟩,
   ⟨6,[0,1,2,4,5,36,58,1126,2961]⟩,
   ⟨10,[0,1,2,40,103,4053]⟩,
   ⟨3,[0,4223]⟩,
   ⟨5,[0,4243]⟩,
   ⟨2,[0,5,1277,1821,1899,2164]⟩,
   ⟨2,[0,5,16,3447,3596]⟩,
   ⟨6,[0,1,3239,3911]⟩,
   ⟨2,[0,2,11,4140]⟩,
   ⟨2,[0,2,4,2786,3882]⟩,
   ⟨3,[0,1,2,4,5,4161]⟩,
   ⟨13,[0,1,2,13,790,1324,3459]⟩,
   ⟨5,[0,1415,3324,3425]⟩,
   ⟨7,[0,1,44,1006,1399,3676]⟩,
   ⟨14,[0,1,2,7,26,4013]⟩,
   ⟨6,[0,1,4,5,655,2010,3527]⟩,
   ⟨17,[0,1,2,14,4159]⟩,
   ⟨2,[0,271,3518,3609]⟩,
   ⟨2,[0,1,2,3,3539,3768]⟩,
   ⟨15,[0,1,2,5,7,35,4107]⟩,
   ⟨2,[0,1,3,43,91,1769,2170,2228]⟩,
   ⟨2,[0,19,4172]⟩,
   ⟨6,[0,2,22,75,525,3937]⟩,
   ⟨10,[0,1,2,4,9,13,17,4019]⟩,
   ⟨3,[0,1,2,7,31,331,4031]⟩,
   ⟨29,[0,1,2,3,3271,3830]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4273 : Prefix digit 4273 :=
  extend_run done4225 tests4273 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4321 : List Test :=
  [⟨2,[0,1,6,99,2592,3752]⟩,
   ⟨11,[0,81,670,1112,2366,2662]⟩,
   ⟨3,[0,1,1953,2261,3821]⟩,
   ⟨3,[0,1,2,3,4,243,4072]⟩,
   ⟨5,[0,1,3,118,3098,3657]⟩,
   ⟨2,[0,10,425,1086,3977]⟩,
   ⟨2,[0,14,4233]⟩,
   ⟨5,[0,1,2727,4052]⟩,
   ⟨2,[0,1,6,4248]⟩,
   ⟨7,[0,1,2,8,3408,3742]⟩,
   ⟨3,[0,5,4249]⟩,
   ⟨2,[0,6,34,629,862,3781]⟩,
   ⟨3,[0,22,3633,3807]⟩,
   ⟨11,[0,1,1552,1926,3916]⟩,
   ⟨5,[0,1,3,38,98,126,756,3483]⟩,
   ⟨2,[0,1,2,3,4,3138,3863]⟩,
   ⟨6,[0,1,2,4,10,1335,4079]⟩,
   ⟨3,[0,4,12,264,3446,3457]⟩,
   ⟨5,[0,1,3,26,49,1433,3857]⟩,
   ⟨11,[0,1,5,9,1503,4073]⟩,
   ⟨5,[0,3465,4047]⟩,
   ⟨2,[0,1,2,4271]⟩,
   ⟨2,[0,2,3688,3926]⟩,
   ⟨6,[0,1,2,43,2585,3970]⟩,
   ⟨3,[0,1,2,4,5,6,875,4083]⟩,
   ⟨2,[0,1,3,13,19,92,4119]⟩,
   ⟨47,[0,1,2,3,4,5,7,11,186,751,923,1159]⟩,
   ⟨31,[0,1,2,3,4,5,7,11,17,97,186,2770]⟩,
   ⟨7,[0,123,442,944,2481,3273]⟩,
   ⟨3,[0,1,2,4274]⟩,
   ⟨3,[0,24,210,4184]⟩,
   ⟨7,[0,2,84,4204]⟩,
   ⟨3,[0,1,3158,4111]⟩,
   ⟨3,[0,1,2,3,7,11,139,601,1139,3053]⟩,
   ⟨3,[0,1,2,10,104,511,4093]⟩,
   ⟨5,[0,1,62,3513,3874]⟩,
   ⟨22,[0,1,2,3,7,11,139,601,1139,3053]⟩,
   ⟨5,[0,1,4,5,26,4201]⟩,
   ⟨3,[0,22,4275]⟩,
   ⟨5,[0,1,3,30,4242]⟩,
   ⟨3,[0,4,4286]⟩,
   ⟨7,[0,1,46,83,4211]⟩,
   ⟨11,[0,1,2,44,2023,2721,3636]⟩,
   ⟨5,[0,1,633,3362,3908]⟩,
   ⟨13,[0,1,2,4,4246]⟩,
   ⟨2,[0,1,7,3285,4066]⟩,
   ⟨3,[0,2,2862,3397,3577]⟩,
   ⟨2,[0,3631,4101]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4321 : Prefix digit 4321 :=
  extend_run done4273 tests4321 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4369 : List Test :=
  [⟨7,[0,1,2,22,1776,4123]⟩,
   ⟨35,[0,1,2,4,6,297,2798,3785]⟩,
   ⟨5,[0,93,1880,3151,3763]⟩,
   ⟨34,[0,1,2,3,4,5,20,84,2006,3875]⟩,
   ⟨10,[0,1,4,758,1792,3941]⟩,
   ⟨5,[0,1,3,70,4215]⟩,
   ⟨13,[0,1,2,4,6,297,2798,3785]⟩,
   ⟨3,[0,2,3,28,4224]⟩,
   ⟨14,[0,1,3,3493,4096]⟩,
   ⟨3,[0,4311]⟩,
   ⟨3,[0,2,3,6,72,4235]⟩,
   ⟨2,[0,1,2,101,873,3607,3626]⟩,
   ⟨5,[0,3,4,65,523,4181]⟩,
   ⟨2,[0,1,912,4280]⟩,
   ⟨2,[0,1,2,3,2915,3117,3675]⟩,
   ⟨3,[0,1,9,3956,3959]⟩,
   ⟨3,[0,3803,4103]⟩,
   ⟨11,[0,1,1548,2542,4124]⟩,
   ⟨2,[0,1,2,3,9,10,13,30,74,86,767,2281]⟩,
   ⟨3,[0,3,10,4313]⟩,
   ⟨2,[0,4336]⟩,
   ⟨7,[0,1,2,4,18,907,4146]⟩,
   ⟨6,[0,2,1527,3279,4036]⟩,
   ⟨2,[0,1,2,3,4,19,3002,4081]⟩,
   ⟨11,[0,35,65,1835,4194]⟩,
   ⟨19,[0,1,2,4,5,3351,4017]⟩,
   ⟨3,[0,5,2763,2905,3999]⟩,
   ⟨3,[0,5,32,3059,4163]⟩,
   ⟨5,[0,1,5,947,2512,2797,3605]⟩,
   ⟨2,[0,5,926,2943,4125]⟩,
   ⟨10,[0,1,8,11,46,1653,4141]⟩,
   ⟨5,[0,3,3332,4169]⟩,
   ⟨7,[0,1,2,3,14,25,3847,3878]⟩,
   ⟨5,[0,1,63,3088,3372,3696]⟩,
   ⟨29,[0,1,4,5,6,316,2169,2723,3718]⟩,
   ⟨29,[0,1,3,4,660,4251]⟩,
   ⟨23,[0,1,2,3,10,4301]⟩,
   ⟨2,[0,8,95,4319]⟩,
   ⟨2,[0,89,3308,3566,3621]⟩,
   ⟨2,[0,1,4,11,2760,3057,3819]⟩,
   ⟨23,[0,1,3,5,7,4302]⟩,
   ⟨2,[0,3344,4259]⟩,
   ⟨7,[0,1,2,3,8,11,4314]⟩,
   ⟨6,[0,1,20,41,1231,2442,4059]⟩,
   ⟨13,[0,1,2,4,3900,4037]⟩,
   ⟨10,[0,1,3697,4218]⟩,
   ⟨26,[0,1,3,4,1437,2178,4149]⟩,
   ⟨5,[0,3,4,105,165,1152,3498,3552]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4369 : Prefix digit 4369 :=
  extend_run done4321 tests4369 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4417 : List Test :=
  [⟨5,[0,1,3,11,39,1961,4195]⟩,
   ⟨5,[0,1,118,3103,4208]⟩,
   ⟨3,[0,3,5,22,71,681,2834,3996]⟩,
   ⟨3,[0,2,16,143,3639,4069]⟩,
   ⟨3,[0,1,2858,4293]⟩,
   ⟨3,[0,1,8,13,50,147,4232]⟩,
   ⟨7,[0,1,2,4,5,11,4295]⟩,
   ⟨3,[0,11,446,4307]⟩,
   ⟨3,[0,1,10,61,112,250,4247]⟩,
   ⟨2,[0,4372]⟩,
   ⟨5,[0,1,2847,4294]⟩,
   ⟨5,[0,1,5,120,3262,4148]⟩,
   ⟨3,[0,1,5,10,13,60,3685,4004]⟩,
   ⟨3,[0,2,3,4,4335]⟩,
   ⟨29,[0,1,2,3,4,17,1369,4239]⟩,
   ⟨3,[0,1,3,24,3110,3670,3831]⟩,
   ⟨5,[0,1,3,4,12,29,57,3069,4078]⟩,
   ⟨14,[0,1,2,4352]⟩,
   ⟨3,[0,1,2,6,138,1926,4252]⟩,
   ⟨2,[0,1,2,4362]⟩,
   ⟨2,[0,1,7,13,1026,4305]⟩,
   ⟨5,[0,1,14,78,3055,4216]⟩,
   ⟨10,[0,1,3,5,33,2587,3330,3871]⟩,
   ⟨2,[0,2,4,7,4334]⟩,
   ⟨2,[0,1,2,75,4343]⟩,
   ⟨3,[0,2788,3932,3960]⟩,
   ⟨13,[0,1,2,10,12,199,4318]⟩,
   ⟨5,[0,1,7,3300,4192]⟩,
   ⟨23,[0,1,3,4,10,3802,4094]⟩,
   ⟨3,[0,2,26,560,2627,2773,3993]⟩,
   ⟨14,[0,1,2,25,4350]⟩,
   ⟨3,[0,1,2,3,4,301,3817,4046]⟩,
   ⟨19,[0,1,2,3,4,2724,4264]⟩,
   ⟨15,[0,1,196,580,1607,4234]⟩,
   ⟨22,[0,2,5,507,2982,3644,3814]⟩,
   ⟨19,[0,2,6,46,88,2629,3655,3843]⟩,
   ⟨2,[0,1,8,10,4374]⟩,
   ⟨2,[0,17,348,2748,4278]⟩,
   ⟨2,[0,3,16,25,1157,1274,2799,4098]⟩,
   ⟨11,[0,1,2,3,65,1775,4290]⟩,
   ⟨2,[0,19,518,2946,4285]⟩,
   ⟨13,[0,1,2,7,2932,4292]⟩,
   ⟨7,[0,1,2,159,4379]⟩,
   ⟨3,[0,2,4,734,2705,3187,4041]⟩,
   ⟨2,[0,97,867,3096,4279]⟩,
   ⟨2,[0,14,3980,4266]⟩,
   ⟨3,[0,3,5,6,11,1479,3635,4155]⟩,
   ⟨3,[0,1,5,13,43,3791,4244]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4417 : Prefix digit 4417 :=
  extend_run done4369 tests4417 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4465 : List Test :=
  [⟨5,[0,3,39,681,4363]⟩,
   ⟨2,[0,3,99,122,4377]⟩,
   ⟨2,[0,2,3,2201,4358]⟩,
   ⟨7,[0,3,46,2810,2966,4255]⟩,
   ⟨13,[0,1,2,9,724,1164,1331,3287,3938]⟩,
   ⟨11,[0,1,3,8,18,23,96,123,1178,2333,4099]⟩,
   ⟨3,[0,1,22,3721,4320]⟩,
   ⟨2,[0,67,2081,2835,4296]⟩,
   ⟨7,[0,2,3,4,75,3378,4284]⟩,
   ⟨7,[0,1,2,4,30,4389]⟩,
   ⟨17,[0,1,2,4,30,4389]⟩,
   ⟨13,[0,1,3,7,47,1597,4349]⟩,
   ⟨10,[0,1,5,4413]⟩,
   ⟨13,[0,1,2,4419]⟩,
   ⟨3,[0,2,5,41,84,2033,3695,4156]⟩,
   ⟨2,[0,2,3,3210,4370]⟩,
   ⟨10,[0,1,3,5,4171,4245]⟩,
   ⟨2,[0,2,4,5,11,19,4402]⟩,
   ⟨2,[0,2,8,10,11,1817,4388]⟩,
   ⟨2,[0,1,4,5,4021,4315]⟩,
   ⟨13,[0,1,2,3,9,26,4424]⟩,
   ⟨2,[0,3,1363,1770,2476,4341]⟩,
   ⟨23,[0,1,2,4,1213,2949,3826,4160]⟩,
   ⟨3,[0,20,66,313,764,4399]⟩,
   ⟨5,[0,1,4,6,3416,4001,4207]⟩,
   ⟨2,[0,2,5,56,105,3166,3825,4230]⟩,
   ⟨19,[0,1,2,375,1692,2130,4354]⟩,
   ⟨10,[0,1,3,5,12,13,41,1327,4003,4151]⟩,
   ⟨2,[0,1,4,14,20,37,38,2137,4386]⟩,
   ⟨5,[0,1,3,5,2100,4414]⟩,
   ⟨2,[0,9,53,4024,4347]⟩,
   ⟨3,[0,1,3,8,3243,4411]⟩,
   ⟨2,[0,1,2,3,24,30,57,1220,3547,4323]⟩,
   ⟨2,[0,4,6,8,296,4226,4240]⟩,
   ⟨41,[0,1,2,3,4,5,6,7,11,17,24,52,186,273,923,1159,2829,3466]⟩,
   ⟨3,[0,2,4,5,3877,4398]⟩,
   ⟨6,[0,3,4,87,2453,3481,3824,4168]⟩,
   ⟨3,[0,1,3,5,8,4170,4329]⟩,
   ⟨13,[0,2,29,36,3806,4396]⟩,
   ⟨2,[0,2,13,115,319,1622,4417]⟩,
   ⟨13,[0,2,4,1125,4438]⟩,
   ⟨2,[0,1,2,2920,3492,4105,4162]⟩,
   ⟨7,[0,1,2,4,87,2775,3666,4340]⟩,
   ⟨13,[0,1,2,6,2620,2674,3139,4338]⟩,
   ⟨3,[0,4,5,22,570,3965,4086,4088]⟩,
   ⟨13,[0,1,4,4455]⟩,
   ⟨3,[0,1,5,20,4267,4330]⟩,
   ⟨5,[0,3543,4077,4348]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4465 : Prefix digit 4465 :=
  extend_run done4417 tests4465 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def tests4483 : List Test :=
  [⟨7,[0,2,3,5,1908,2097,3313,4394]⟩,
   ⟨14,[0,1,4,5,9,19,1242,2741,4406]⟩,
   ⟨3,[0,2,5,556,1306,1596,1809,3170,3246,3486,3656]⟩,
   ⟨6,[0,1,3,7,4458]⟩,
   ⟨6,[0,1,2,3,4,5,18,20,4089,4366]⟩,
   ⟨3,[0,3073,4448]⟩,
   ⟨14,[0,1,5,12,1684,4449]⟩,
   ⟨13,[0,1,4,4463]⟩,
   ⟨15,[0,1,3,4,5,1788,4002,4405]⟩,
   ⟨5,[0,1,5,4470]⟩,
   ⟨17,[0,2,4,5,23,40,1035,4188,4351]⟩,
   ⟨2,[0,15,59,4217,4408]⟩,
   ⟨10,[0,1,4,8,20,127,4456]⟩,
   ⟨3,[0,1,2,5,3950,4070,4356]⟩,
   ⟨22,[0,2,5,3072,4464]⟩,
   ⟨14,[0,1,2,4,7,104,3591,3899,4404]⟩,
   ⟨6,[0,4,5,8,4476]⟩,
   ⟨10,[0,1,2,4,2665,3496,4080,4416]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem done4483 : Prefix digit 4483 :=
  extend_run done4465 tests4483 (by decide +kernel)

def atIndex (i : ℕ) : ℕ := if i < 4483 then digit i else 2

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime := by
  unfold atIndex
  split_ifs with h
  · exact done4483 i h
  exact Nat.prime_two

end A162657.Eleven.JointPrimes

/-!
# Index map for BankPrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.BankPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 3 then
    if j < 1 then
      (13,0x722b929ca0e627323999ccee6873b39e1cf4e7d7413a31d1ae8f748ba4dd50eab75b3addd70eb975f3afdd82ec276abb5ddb4edb7703b89dd6eec7783bcddfcf00783bc21e16f0e78a3c55e2cf17791bc91e4cf277943d09e86f4d7a83d45ea4f567abbd7dec0f657b43db1edaf757bb3df1f02f8d7c73e51f2af977cc3e69f3cfa77d4beb9f60fb47e53f2dfbcfe77f73fc5ffd004803c02201b00e808404a03301a80fc08605103181940ce07b03f822c11a08f048827414a0b705d82f417e0c306283241c20e307283a41d60fb07e845c23a11f09d853c2a21530b1860431e1990cd87243961d70ec878c3da1f10f9880c416211110889445e23f121896c4c62a1165)
    else
      if j < 2 then
        (13,0x502a839426a1f5102885446a3751ea9054a2a5c530a9ad4d8a73543aa2151ea9d54faa9155eab055b2b09586ac8568ab495a8ad6572abb15f8b08585ac4162ab1c5982cc966ab3959ead6d6bcb6b5b7ade16f4b845c52e31726b995cf2ee9782bc35e22f457acbd85ee2f897e2bf55feb00d80ac1460fb0c1864c3561c30f9884c4a625b1358a0c5d63031858cec6c63931ed90ac86645323991ec9264bb269938c9f650b2b596ecbb66133259b4cdd671340da22d1268cb46da38d2769a34e1a84d5c6afb5b9aead776bcb63db2ed996ceb681b42da36d536adb5cdbc6df374dbc0de26f5b7bdbe0dfb6ffb80dc0ae087063839c24e1770cb899c50e2a71cb8f5c7ee43)
      else
        (13,0x298951caaa5592ad1590ace56b2b715c8af25822c7166cb525aa2d716d4b785bd2e29718bb45e32f31800c066083079850c2a61630c18acc76641326193cca866433299a4ce06733439a20d126913491a4cd2c6983641b54dbe6e33759bc4dec6fe3801c38e2071338d1ca4e5672f3989d18eaa7563b01d8ceda7763bb9e14f1a7923ca1e68f387ab3d79ec4f727d43eb1f6cfb87de3f11f90fde7f53fb9ff500c808405a03502081140b206904482441f211109288344ba2951548ad45722cd1728ba45ea3111908d846ca38d20490e488246124292c49924cd26893f4a0a53529e9504b025ad2e49754c0a61d31898d4c7264132a99b4d0269535e9b14d9a7793d49ef)
  else
    if j < 4 then
      (13,0xbd85f42fc1800c1063031c18f0c8864c32a1980cf86883501ab0d686b835e1b40db06e43741c40e4872c39e1d10ea07643b61dd0f007a83d61f10fc880441020d10a086c43a21f111889445622d11808f048224712609484ac25b12e897c4d226d13d09fc5062841468a3853429f1548ab05602b815e0b205942cf1698b545b22da16e8ba85de2f417b0c4463c3291960cbc66033d19f0d0468c3481ab8d646ce3691b68db86f43841c30e2c7323a51d60ec07623b71dd0ef87903d01eb8f8c7ca3e81f70fec84842521490a886643421e110089a45722e91808c246923891d08f247b240121892849524c12909544ab25d92f099c4d327313a09d84f327d943ca2252b)
    else
      if j < 5 then
        (13,0x1900cc06803501b00dc07203a01d80f007a03e01f8104084043022811808e048024812809a04e02801440a405302a01540ac05702c01640b405b02e817c0c0061031018c0c8065033019c0d206a03681b80e007303a01d40ec07803c81e80f607d03f8200102082041821410c087045022c11e092049825012c09704c026413609d04f82801440a505682bc1600b105902cc16e0ba05e03081860c5063832c19e0d106a03541ae0d806c83801c40e307203981d20ea07803cc1f00f907d03f0208105083842421610c086843821e112089846023211a08d848024212309284b426013209984e427a13f0a3052429614c0b105902cc1670b405a42d616c0b885d42ec17a)
      else
        (13,0x1001000c008005003001c010009005002c01800d007003c020011009004c02801500b005c03001900d006c03801d00f007c040021011008c048025013009c05002901500ac05802d01700bc060031)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.BankPrimes

/-!
# Index map for ArcPrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.ArcPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 2 then
    if j < 1 then
      (13,0x553aaa5562acd5732bad5e4af75812c3d634b3e5a12d15690b565ad2d9d6d2b885c6ae5d744bac5d8aed9790bcf5efaf8d7c8be95fdb01d81ac0e612b0a5856c2c61bb0f987ec40622b1658dec7464ab2e597accd668b3959d2cea676b3c1a40d2169234d5a80d4a6a5b539aa8d566adb595ad4d786bf3601b0ad9a6dab739bacddd6ef377dbd2dec6f6b829c3ae23720b909c8ce4c729b9a9cd6e7573fba41d24e957553af1da2ed877a3bfde0af06784bc31e20f1878dbcade68f3579b3d05e8cf497ac3d75ee2f747bbbdfdf0af867c5be41f58fb77de3f51fb6fea7fac00600701580b40ae06d04d827c1460ad08284842461710ee87843d62191288a3455a2c5169)
    else
      (13,0x2cb9678b405a52df9700b845cb2e89748bb05dc2f117b8bf462131418b4c7265032a996ccd867133a19dccf067e3401a20d2069a3519ad0d6e6c236e1b84dc46ea37c9be8e1871438c1c70e3c73039a1cece7e7403a69d4cea876a3b71dc8ef077b3c49e78f487a63d41eb8f647c43e29f3cff47fc405209505682c417a0c1070848425a1510b885d431a1c90fa87f444a22911c890449a2791408b1467a36d1d48f9485a43d22291348ea48926293749da5012949514aba5612b695f4ba25e931498f4cca6b135c9b84dfa7193a69d44eb276d3b89df4f1278d3d09e94fa27f9406a0a5062871454a2e51829514aaa5a531298d4e2a7c53f29fd504a85545aa31526aa0)
  else
    if j < 3 then
      (13,0xd606b435e1b00d886d43761bc0e1071838e1cd0e787403b01da0ed877c3c21e20f207a03da1ee0f807d83f61fe101882c424218111088c44c23111b08e448c24b12609504ae26113189cc4e827b1400a0450c28714d0a8054c2a81550abc5642bb15e8b205982cf1700bc45ee2f817c8bf860a30b1868c5863831e1988ce067633e1a10d146983521ab0d686ce36f1b80dfc71438c1c68e407263941cb8e987523af1da8ef87843cd1e98f687ce3f01fa100480c40e207906484242321410d8880444223112089244a227113c8a045223291b08da48924c926893c49f250929c9944cf269134c9c64e52819410a2652829494eca7a53f2a4154cacc56d2bb163cb26594)
    else
      if j < 4 then
        (13,0x24812809604c026813809e05002881480a605402b01600b205a02d81700ba05e02f81800c206203201940cc06703401a40d606d03701bc0e007103901d00ea07603c01e40f407b03e01f40fc07f040020c10a086045022c11808d047023c12009204b025c13009904d026c13809e05002881460a5053029c1520ae05802c41640b305a02d416c0b805d02f017a0c106203141920ca067033c1a60d406c036c1be0e107103901cc0ed07783c81e60f907d03f01fe101082841c21210b086843822411308a846023a12409304a025212a09604d026a13709c04e827c1420a185142901490a505342a61580ad05742c01630b685b82de1790bd061c31a18f0c986643381a2)
      else
        (13,0x8008006004002801800e008004802801600c006803801e010008804802601400a805802e01800c806803601c00e807803e0200108088046024012809804e02801480a805602c01680b805e03001880c806603401a80d806e03801c80e807603c01e80f807e0400208108086044022811808e048)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.ArcPrimes

/-!
# Index map for WidePrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.WidePrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 11 then
    if j < 5 then
      if j < 2 then
        if j < 1 then
          (13,0x4f827813a09c04d826813209804b825812a0940498248122090047823811a08c0458228112088043821810a084041820810208003f81f80fa07c03d81e80f207803b81d80ea07403981c80e207003781b80da06c03581a80d206803381980ca06403181880c206002f81780ba05c02d81680b205802b81580aa05402981480a2050027813809a04c0258128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001780b805a02c01580a8052028013809804a024011808804202000f807803a01c00d806803201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000)
        else
          (13,0xa0850027e13e09e84f027613a09c84e026c13509a04cc26413109804bc25c12d09604ac254129094049c24c125092048c244121090047c23c11d08e046c23411908c045c22c11508a044c224111088043c21c10d086042c214109084041c20c105082040c20410108003fc1fc0fd07e03ec1f40f907c03dc1ec0f507a03cc1e40f107803bc1dc0ed07603ac1d40e9074039c1cc0e5072038c1c40e1070037c1bc0dd06e036c1b40d906c035c1ac0d506a034c1a40d1068033c19c0cd066032c1920c8063831818a0c406183081820c005f82f817a0bc05d82e81720b805b82d816a0b405982c81620b005782b815a0ac05582a81520a8053829814a0a405182881420a0)
      else
        if j < 3 then
          (13,0xf887c03de1ee0f687b03d61ea0f487a03ce1e60f2878c3c21e00ef87783ba1dc0ed87643ae1d60ea074c3a41d10e7872c3941c90e4071838a1c40e187083821c00df86f837a1bc0dd06e43701b70db06d43681b30d886c035e1ae0d686ac3541a90d4069c34c1a50d2068c3441a10d0067c33c19d0ce066c3341990cc065c32a1940c986483221900c7863831a18c0c586283121880c3861830a1840c186083021800bf85f82fa17c0bd85e82f21780bb85d82ea1740b985c82e21700b785b82da16c0b585a82d21680b385982ca1640b185882c21600af85782b815b0ad05642b01570ab05542a81530a905442a014f0a7053429814b0a505242901470a30510286142)
        else
          if j < 4 then
            (13,0x1520a8c5442a114f8a7853a29c14d8a6853229814b8a545282931490a4452028f1470a3451628a1448a2050a2841418a0850227f13f09f04f427913c09dc4ec27513a09cc4e427113809bc4dc26d13609ac4d4269134099c4cc26513209884c226012f89744b625a12c89604ac25512a094c4a4251128093c49c24d126092c494249124091c48c245122090c48424111f88f847a23c11d88e847223811b88d446823311908c446022f11708b445822b11508a44502271130894448223111088444021f10f087443821b10d085c42c21510a084c422210107883841a20c1058828412208103881840a20410108044001ff0ff07f43f81fb0fd07e43f01f70fa87d03e61f2)
          else
            (13,0x1b60dac6d43691b40d9c6cc3651b20d8c6c43601af8d786ba35c1ac8d606ae3551aa0d4c6a23501a70d3469834a1a48d2068e3461a20d0c68234019f8cf867a33c19d0ce467033719b0cd46683331990cc466032f1970cb465832a1948c9864a3241918c8864232018f0c7063631a18c0c5c62c31518a0c4c6223101878c3861a30c1858c246103061828c106063021808bfc5fa2fb17d0bdc5ec2f517a0bcc5e22f01778bb85da2ec1758ba85d22e71728b905c62e21708b805be2de16e8b705b62da16c8b605ae2d516a0b4c5a42cf1670b345962ca1640b1c58a2c41618b085822bf15f0af05742b915c0adc56c2b515a0acc5642b11580abc55c2ad1560aa454e2a5)
    else
      if j < 8 then
        if j < 6 then
          (13,0x21d10e487043721a90d086643221890c085e42e21690b085642a214909884a424211107c83c41d20e106c83441720b1054828413209104482040d206102c812408203901880a40420190088003fe1fe8ff07f63fa1fc8fe07ee3f51f98fc87e03ee1f68fb07d63ea1f48fa07ce3e61f28f8c7c43e11f00f787ba3dc1ec8f607ae3d61ea8f487a23d01e78f387963ca1e48f2078e3c61e28f0c7843c01df8ef877a3bc1dd8ee87723b71db0ecc7623b01d70eb47583ab1d50ea074e3a61d28e907463a11d00e7c73a39b1cd0e647303961ca8e4872038f1c70e3471838b1c50e2070e3861c28e107043811bf8df86fa37c1bd0de06ee3761ba8dd06e63721b88dbc6dc36d)
        else
          if j < 7 then
            (13,0x2829408a0250027f93f89fa4fc27d93e89f24f827b93d89e64f227713b49d84eb27513a49d04e6272138c9c44e1270137c9bc4dd26e136c9b44d926c135c9ac4d526a134c9a24ce26693309964ca264131c98c4c426193089824c025f92f897a4bc25d92e89724b725b12d49684b325912c095e4ae25692b09564aa254929894a4a4251928894049d24c125c92a4942499248922490247923891a48c2459228910487243121490648224092008fe47e23e91f08f647a23c91e08ea47423991c48e046f23611ac8d246823391988ca46423191888c246022f91788ba45c22d91688b045722b11548a8453228914089a44c225912088c445221910888043f21f10f487843b)
          else
            (13,0x2e49720b8e5c62e29710b865be2de96f0b765ba2dc96e0b6e5b62da96d0b665b22d896c0b5e5ae2d696b0b565aa2d496a0b4e5a62d2168cb445a12cf9674b3859b2cd1664b305962ca964cb245912c81638b1a58a2c4961cb0c5852c2160cb045812c015fcafa57c2bd95e8af25772ba95d0ae65722b895c0ade56e2b615acad45692b4159caca5642b19588ac055f2af1574ab855b2ad1564aae5552aa1544aa054f2a71534a9654a2a49520a8e5452a2150ca845412a014f0a7653a29c94e0a6c53529994c8a6253029794b8a5a52c29594a8a525282939498a4a5232911484a4051f28f146ca3451928c145ca2c5152891444a2050f2871434a1850b2849420a0e506)
      else
        if j < 9 then
          (13,0x3499a48d2268e3461a2cd146893441a1cd0c6853419a08d0267f33d99e8cf267833b19d4ce667233819bccdc66d33599a8cd26683331994cc86633311984cbe65e32e9970cb665a32c995ccac6543299948ca264f3271934c9864b3251920c8e646322190cc8464131f98f8c7a63c31d98e8c7063731b18d4c6863231898c0c5e62e31618acc546263129890c466223109880c3e61e30e186cc3461930c185cc2c61530a1848c226103079838c1a60c3059828c106053019808c026002ff97f8bfa5fc2fd97e4bee5f62fa97d0be65f22f897c0bde5ee2f697b0bd65ea2f497a0bce5e62f2178cbc25e02ef9778bb85db2ed1764bac5d42e99748ba05cf2e71734b985ca)
        else
          if j < 10 then
            (13,0x3b09d80ebe75e3ae9d70eb675a3ac9d60eae7563aa9d48ea27503a79d30e967493a41d18e887433a11d04e8073e39e9cf0e7473939c1cdce6a7333991cc4e5e72e3961cace547293941c9ce4c7253921c88e4272038f9c74e3671a38c9c5ce2c7153899c48e227103879c38e1a70a3849c18e0a7043819c08e0270037f9bf8dfa6fc37d9be0dee6f637a9bd0de66f23789bc0dde6ee3769bb0dd66e93741b9cdcc6e53721b8cdc06df36f1b6cdb26d836b9b58daa6d43691b40d9e6ce3669b30d966ca3649b20d8c6c43619b04d7e6be35e9af0d766ba35c9ae0d6c6b23589ac0d5e6ae3561aacd546a93541a9cd4a6a23509a80d3e69e34e9a70d3669834b9a58d2a694)
          else
            (13,0x41820b505882a414209d04c824411a08904282040fa07903a81c40d206503081740b2055028813409204502080f407203501880b404a02100e806402a011006802400a000ffe7fe3fe9fecff27f83fb9fd4fe87f33f91fc4fe07ef3f71fb4fd87eb3f51fa0fce7e53f21f8cfc47de3ee9f70fb67da3ec9f60fae7d63ea9f50fa67d23e89f40f9c7cd3e59f28f927c73e31f0cf847c03df9ef8f7a7bc3dd9ee8f727b83db9ed8f6a7b43d99ec4f607af3d69eacf527a53d19e88f427a03ce9e70f347993cc1e5cf2c7943c91e40f1e78d3c61e2cf147883c39e18f0a7843c19e08f027803bf1df4ef87793bb9dd8eea7743b89dc0ede76d3b61daced27673b29d90ec6762)
  else
    if j < 17 then
      if j < 14 then
        if j < 12 then
          (13,0x47ea3ed1f08f747b23d51e48f147823bd1dc8ec475a39d1cc8e5472238d1c48e146fa3751b88da46ca3611ae8d646aa3511a48d1468233919a8cc465a3291928c8463a31918a8c4461a3091828bf45ea2f11768ba45ca2e116e8b645aa2d11668b245822bd15c8ad45622ad1548a945422951488a2450a28113e89d44da26913289844ba255128893449224511e88d446222110e886442a211106882440a2010fc87c43da1e90f287843ba1d90ea874439a1bd0dc86d43621ad0d4869434219d0cc86543221890c286042fa1790b485842ba1590a8853429214109e84e426a131092848423a11908a844421a10908283f41f20f507883a41ca0dd06c83541a20cd064831)
        else
          if j < 13 then
            (13,0x4e2a7113869c24e026f937a9bc4dd26e536e9b54da26cd3649b14d826bd35a9ab4d526a134e9a64d2a6913469a24d0a68133c99d4ce266d3309974cb26553289934c9264532098e4c6a6313169894c4261d30c9844c1a6093029804bfa5f92fa97b4bca5e12ee9764baa5cd2e49714b825bd2dc96d4b625ad2d49694b4259d2cc9654b1a5892c29604afa5792ba95c4ad25652ae9564aaa5512a69524a8a54129e94e4a6a5312969494a4251d28c9454a2250928293f49f24f527893a49ca4e126c93549a24cd264930497a4b925892b494a4a124c925491a48524091f48f247123691a48ca46122e91648aa4512249104872435212908483a41920a90348124052008ff)
          else
            (13,0x54daa69532a9854b2a55528a92548aa4151ea8d5452a25510a875432a11506a8153ea9ed4f4a7953c29dd4eaa74539a9c94dea6e536a9b14d6a6a534299d4cca6553229854c0a5f52f29754b8a5b52ca9614aea53528a94149ea4d526292d494a48523a91948aa44521a909482a4051fa8f947aa3c51da8e9470a3751b28d1466a32518a8bd45aa2c515a8a5450a25512288d442a2050fa87943aa1b50d2865430a1750aa851426a12508a84141ea0e506a829412a085032815408a02500a8013fe9fc4fda7e93f29f84fba7d93ea9f34f927c53e09ef4f727b53d89eb4f5279d3cc9e54f227853bc9dd4ee27693b29d84eba7553a09cf4e727353989cb4e527253909c7)
      else
        if j < 15 then
          (13,0x5b12d856c0b5f5af2d756b8b5b5acad616aeb545a9ad496a2b505a72d35696b4a5a4ad1d68cb445a1ad05680b3f59eacf1676b3a59cace166eb3659aacd1666b32598acc165eb2e596acb1656b2a594aca164eb26592ac91646b22590ac8163eb1e58e2c6d630b1758b2c55626b12588ac4161cb0d585ac25610b07582ac11606b0157fabf95faafc57dabe95f2af857b2bd55e8af3578abbd5dcaed5762bad5d4ae8573ab955c8ae35712b855c0ade56eab695b2ad856bab595aaad4569ab495a2acf5672b31596aca564ab2158aac4561ab09582ac055f2af5578abb55d2ae5570ab755b2ad5568ab35592ac155eaae556aab1554aa85532a91546aa154faa7953aa9c)
        else
          if j < 16 then
            (13,0x61e30e9870c3661ab0d1866c32618b0c185ac28613b089842c2060fb07983ac1c60db069832c1860b3055828c136093045820c0c605b029812c086033015806c02600b0017febfe5feaff17f4bf95fc2fdd7ecbf55fa2fcd7e4bf15f82fbd7dcbed5f62fad7d4be75f32f957c4be15f02f797babdc5edaf697b2bd85ebaf597a8bd35e92f457a0bce5e6af2d794bc95e3af11786bc25e0aefd778bbb5dd2edd768bb35d92ec175ebae5d5aea9752ba85d32e95748ba25d0ae8173eb9e5ceae71736b9a5ccae6172cb945c9ae49722b905c62e2d714b895c3ae15708b835c12e056fcb7d5bdade96f0b775bb2dd16e6b725b8adc16deb6e5b6adb16d6b685b32d956c8b63)
          else
            (13,0x67fb3f99f8cfb67d33e19eccf567a33cd9e4cf1677b3b19d6ce8673b3919c6ce2670b3819becde66eb3719b6cda66c335d9accd566a334d9a4cd0667b339998ccb6653325990cc76633315988cc36613305980cbf65f32f1976cba65c32dd96ccb565a32cd964cb0657b2b995acab65532a5950ca76533295948ca36513285940c9f64f3275938c9b64d3265930c9764b3251926c92648b24191ec8e646b231916c8a644b22190cc85642320d904c8164031f98fac7c63db1e98f2c7863bb1d98e6c72638b1b58d8c6b63531a58d0c67632b1918c4c61630317d8bcc5d62db1698b0c5762b31558a8c53628313d89ac4c625b129892c48623b119888c43621310587cc3d)
    else
      if j < 20 then
        if j < 18 then
          (13,0x6e1b709b80dbf6df36f5b78dbb6dd36e5b6edb66da36cdb62db06d7b6b9b5adac6d5b6a9b52da76d33695b48da36d13685b40d9f6cf3675b38d9b6ccb661b2ed966cab651b26d926c8b641b1ed8e6c63629b12d886c2360db02d7d6be35edaf4d796bc35ddaecd756ba35c9ae2d706b7b5b9adad6c6b5b5a5ad0d676b33595ac8d636b0b581abed5e6aeb571ab4d596ac355daaad536a8b541a9ed4d6a63521a8ed466a2b511a86d426a0b4fda7cd3d69e34eda72d3869bb4d9a68d3369934c5a60d2f69734b5a58d2b69534a5a4ed26692b48da44d2168fb479a3ad1c68db469a32d1868bb459a2ad14689b449a22d106873435a18d0b6853425a10d07683340da04d00)
        else
          if j < 19 then
            (13,0x74b3a51d26e91747ba39d1ae8c745ba29d12e88743ba19d08e837413a05d00e7e73eb9f1cf6e7a73cb9e1ceee76739b9c9ce2e70737b9b9cdae6c734399dccce65732398dcc4e617303979cbae5c72db969caee547293945ca0e4e726b92dc94e49724391dc8ae4371fb8f5c78e3b71d38e5c70e3771ab8d1c66e32718b8c1c5ee2e716b8b1c56e2a714b8a1c4ee26712b891c44e2170fb879c38e1a70cb861c2ee1670ab851c26e12708b839c1ae0c704381dc0ce05702380dc04e0170037fdbfcdfc6fdb7e9bf2df86fbb7d9beadf36f937c5be0def6f737adbd4de86f3b799bcade36f13781bb8ddb6ed3765bb0dd76eab751ba6dd26e8b741b98dcb6e4371db8cdc4)
          else
            (13,0x7b2bd91ec6f627b0bd81ebef5e7ae3d69eb2f577ab3d55ea6f527a8bd41e9cf4d7a63d2de8ef447a1bd09e7ef3e79ebcf1e76f3a79c3cdde66f32798bcc1e5ef2e796bcb1e54f297943c9de4cf257923c8de44f217903c7de3cf1c78cbc5de2cf1578a3c4de24f11787bc39e1af0b7853c21e0ef04781bc09e02f0077fbbf9df8efb77d3be5df0ef677abbcdde4ef17783bbdddaeec775bba9dd2ee8773bb99dcaee4771bb89dc2ee076fbb79db8edb76d3b65daeed676abb51da6ed27673b2dd94ec97643b1dd8cec5761bb09d82ebf75f3af5d72eb875bbad9d6aeb37593ac5d60eae756bab1d56ea97543a9dd4cea57523a8dd44ea174fba79d3ae9b74d3a65d30e97)
      else
        if j < 21 then
          (13,0x81640aa0510278134096049023811408603f01e80e406e03501980c405e027012808c04201f00e806c03201700a804c02200f005802400a000fff7ff3ff5ff8ffa7fcbfe1fecff47f9bfc9fe2fee7f6bfadfd2fe87f3bf99fcafe47f1bf89fc2fe07efbf79fb8fd87ebbf59fa6fd17e83f3df9cfcd7e63f2df94fc97e43f1df8cfc57e23f0df84fc17e03efdf7cfbd7ddbee9f72fb87db3ed5f68fb27d8bec1f5efae7d6beadf54fa97d43e9df4cfa57d23e8df44fa17cfbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f1ef8e7c6be31f14f897c43e11f06f827c0be01efef7d7be3dedef4f797bc3dd9eeaf737b93dc1edef6e7b6bdb1ed6f6a7b4bda1ecef66)
        else
          if j < 22 then
            (13,0x872438e1c50e1870437e1bd0dd86e436e1b50d986c435e1ad0d586a434e1a50d1868433a19b0cc865c32a1930c8863c31a18b0c4861c30a1810bf85f42f61790ba85cc2de16d0b585a42ce1650b185842be15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a13109784b4256127092847c23a11908b8454226111087843421210708184041fe0fd07d83e41ee0f507983c41de0ed07583a41ce0e507183841be0d906b83541a60d1067832c1920c7062830c1820bf05e82ec1720b705a82cc15e0ab054829c14a0a104e826412e095048823c11a08b044821c10a08304081fc0fa07b03c81dc0ea07303781ac0d2067032818c0be05d02d)
          else
            (13,0x460630117f8bf45f62f917b8bd45e62f11778bb45d62e91738b945c62e116f8b745b62d916b8b545a22cf1668b2c5922c71618b0457e2bd15c8adc56a2b31578aac5522a71528a8c54229f14e8a6c53229714a8a4c52228f1458a2450e28514189fc4fa27b13c89dc4ea27313889bc4da26b134899c4ca26313089744b625912b89544a624f126892c49224712188fc47a23b11c88dc46a23311888bc45a22b114889c44a223110887c43a21b10b8854426211107883441620910388144061ff0fd87e43ee1f50f987c43de1ed0f487943c61df0ed87643ae1d50e9874439e1cd0e5)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.WidePrimes

/-!
# Index map for FinalPrimes

The local numbering is used by the packed multipliers. Primality
follows from the common table for every index.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.FinalPrimes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private def block (j : ℕ) : ℕ × ℕ :=
  if j < 3 then
    if j < 1 then
      (13,0x5902bc1580ab05482a014e0a6052028c14409f04e026c13409904c025c12c09504a024c124091048023c11a08c0458228112088043821810a084041820810208003f81f80fa07b03d01e00ee07603981c80e207003681b00d4069034019c0cc065032018c0c4061030017c0bc05d02e016c0b405902c015c0ac05502a014c0a4051028013c09c04d0260128092048023811808a044021810808204001f80f807a03c01d80e807203801b80d806a03401980c806203001780b805a02c01580a8052028013809804a024011808804202000f807803a01c00d806803201800b805802a0140098048022010007803801a00c0058028012008003801800a0040018008002000)
    else
      if j < 2 then
        (13,0x132898c4c225e12e095c49c24b123090047a23911988c444421e10c884c42020c10087f83f81f50fa07b03d21e60ef87783b41d80eb87543a01cf0e707343981ca0e307143841c00de06e43661b20d886bc35a1a60d2868833e1990cc06583281910c786343141890c4061430817e0bd05c82e216f0b705b42d21630b005782ba15b0ad05602ac1550a9854829e14d0a605242901460a2850c28213e09e84e827213809b84d025c12c094849c24c124091848823e11d08e045422010d086042821210108003fc1fa0f607983c81e20ec07283901c40e1070037c1ba0dc06b034c1a40d1068033c19c0cd06583281920c606183041800bf05f02f41780bb05c02d816a0b4)
      else
        (13,0x27a93d09e24f0277939c9a64d026793289924c525f92e49704b1254127093649a24c925890847723b11c88dc46c23511648a8450227912088e446222110484e42020c103c81c40a20310047fe3f61fa8fd07e23ef1f20f7c7ba3db1ec0f587a83cc1e38f107823be1dc0ed07643b01d30e8873c39c1cd8e607243911c48e0c70037f1bd8de46e036f1b50d9c6c235b1ad0d3c69a34c1a58d1868634119f8cf86563281938c9463e31e18e8c6462c3121868c2c6143071828c005fe2fc1798bc85de2ea1740b985c62e016f0b585a82d31688b4059e2c91640b185802bd15b8abc5562aa1538a8453e29a14b0a545242901468a3050628114009f44f227313809b84ce266)
  else
    if j < 4 then
      (13,0x450227913889a44b224d11688a444a1c50e085b42ca15d0aa854428a12908083b41720b105682940d9fe8fec7e93f31f84fc07df3ea9f30f947c83e09ec8f5c7ac3d51ea4f507a73cf9e6cf2a7933c89e38efe77a3b99dc8ed07663a71d28e8e74539f9ce0e6c72d3919c30e167083839c14dba6dc36d1b4cda26c73629b08d806b53599ab4d4c6a434c9a3cd1a68834219f4cf867833a19b0cce66032d9960caa6503249918c8a64031998c8c526273109874c2660b304981cc0c6042fc17c0bca5e22f01774bb85d72ea9748b825bf2d49698b3e5972c99630b165892c41618afc5782b09580ab05562aa9548a985482a314f8a6e53429814a4a5052428e9470a2850a)
    else
      if j < 5 then
        (13,0x643b2018fec7563a31c18dcc66631b1718a4c516273115876c39617b0b9858c2a614b099848c2360db05d81ec0e603b0117d0bd55e7af3178cbc55e02ef977abbb5dcaee176abb25d6aeb174eba35d12e5571eb8e5c32e016feb7c5bcadd56d4b565aaad3d69cb4c5a12c75632b145862c2960cb0057eabc15d6ae956fab715b6ad05672b3558eac655faaad54aaa254baa39500a7653829a54c6a565292939492a3951aa89d44ca2250b282d414a074fea78d3c09dc4ea27493a29c14dda6d935299f4cd263d30a97c4ba25912be95b4aba545286935496a4a924e92448ea45921890b48524111fc8fc47d23d11e68ed47523a51d08e046f234d19e8c045f229d14c8a3)
      else
        (13,0x460a2bb1588a044be245120888c4021fd0f3867c3061770ae84cc25211b08583741b60cd06382c414209303881840a604101d80a4019ff6ff77f83fbdfd8fdd7ed3f65faafd27e13ecdf40f917c3bdfdefcf5b7aa3d3de94f487a2bd01e72f3478ebc69e30f0a77fbbf5deeeee76ebb41d9eecd7663b11d80ebb75d3ad1d5eea074e3a15cfee7573a39a9cd2e5f72cb961cace55727b911c80e3e71b38a5c46e2070db841c1ee0b704b7f5be8dec6f23785bbedcf6e6b729b92dc56e0b6e1b64da86cd3635b16d876c33609afed7e6bc35cdacad626a93539a92d3a6943485a40d0f682b411a02cfd67cb3dd9dcce666cb2c5960cac)

private def offset (i : ℕ) : ℕ :=
  let p := block (i/160)
  (p.2 >>> (p.1 * (i%160))) % 2^p.1

def atIndex (i : ℕ) : ℕ := JointPrimes.atIndex (offset i)

theorem atIndex_prime (i : ℕ) : (atIndex i).Prime :=
  JointPrimes.atIndex_prime _

end A162657.Eleven.FinalPrimes

/-!
# Removing the prime 1933

The sum for 3^321 contains precisely one copy of 1933 and no 11.
The sum for 11^27719 and chains of factors r dividing t+1 pay
for the power of 3 and for all auxiliary primes. Only the identity
of the resulting divisor sum matters for the check.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Bank
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries a 12-bit prime index and a 9-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 21)
    let p := BankPrimes.atIndex (y%4096)
    let e := (y >>> 12)%512
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 21)
      have hp := BankPrimes.atIndex_prime (y%4096)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _



private def code : ℕ :=
  (0x100088b8044600223601120008908044940224c01128008970044c402264011330089c8045080228e0114e008ae804580022c401163008b30045a4022d60116c008ba0045d8022f801183008c28046180231a01190008c880464c0234a011a9008d60046c002362011b2008da0046e002376011c0008e080470c0238e011ca008e8804754023b2011da008ed80477c023c8011e8008fc0047f4024060120500903804820024140120b00906804838024360121d009138048a80245e012380091e0048f4024880124600928004944024a8012560092d004974024c201268009358049b0024e0012740093a8049e0025000128100941004a0c0250e0128900945804a3c02522012940094b004a5c025320129b00952804a980256e012bf00962804b1802590012ce00968004b50025b4012df00972004b94025d8012ed00979804be0025f2012fa0097e804c040260a0130800986804c380262e0131b0098e004c7c0264e0132900995004cd00266c013380099d004cec0267c01341009a1004d0c0268a01348009a4804d2c0269f41350 * 2^0 +
      0x2000010010080100400c020080100500803004020020120100a008058040300201a0100e008078040400202201012008098040540202e010180080c80406c020380101e0081000408402044010230081200409c020520102a008158040b00205a0102e008178040c802066010350081c0040e4020740103b0081e0040f40207e0104000822004120020920104b00826004134020a0010530082b004160020b20105c0082f004184020c601065008330041a4020d40106b008360041b8020e2010730083a8041d8020f00107a008418042140210c01087008450042380211e01092008498042540212c010990084d8042700213c010a0008518042940214c010a9008550042b40215c010b10085a0042f00217c010c1008610043300219c010cf00868004344021a6010d50086c004370021ba010de0086f804380021c8010eb008790043d8021f2010fa0087e0043fc02202011030088200442c0221a011 * 2^3200)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem checked :
    let z := unpack 512 code
    Nat.Coprime (1933*11) z.m ∧ 1933 ∣ z.w ∧ Nat.Coprime (1933*11) (z.w/1933) ∧
      hit z.m z.w 11 27720 := by decide +kernel

theorem pay (a b : ℕ) (hq : Nat.Prime 1933) (ha : 27720 ∣ a+1) :
    Realized (11^a*1933^b) := by
  have hp : Nat.Prime 11 := by decide
  let z := unpack 512 code
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  obtain ⟨hc,ht,cw,hd⟩ := checked
  rw [mul_comm]
  refine rescue (s:=1) (Z:=z.m) (w:=z.w/1933) hq hp (by decide) hz.1 hc
    (by rw [pow_one,hz.2,Nat.mul_div_cancel' ht]) cw ?_ ?_
  · rw [sum_range_one,pow_zero]; exact hp.not_dvd_one
  · rw [hz.2]
    exact ((hit_iff hp).mp hd).trans (mul_dvd_mul (geom_multiple ha) (dvd_refl _))

end A162657.Eleven.Bank

/-!
# Two complete sets of shifts for a prescribed order

A pair of shifts can be selected after the exact valuation is known.
All divisibility tests are verified by the kernel.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Arc
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries a 12-bit prime index and a 9-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 21)
    let p := ArcPrimes.atIndex (y%4096)
    let e := (y >>> 12)%512
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 21)
      have hp := ArcPrimes.atIndex_prime (y%4096)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _


def Valid (q k g s y : ℕ) : Prop :=
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  Nat.Coprime (11*q) z.m ∧ 11^s*q ∣ W ∧ Nat.Coprime (11*q) (W/(11^s*q)) ∧
    hit z.m W q k

instance (q k g s y : ℕ) : Decidable (Valid q k g s y) := by unfold Valid; infer_instance

theorem valid_offer {q k g s y : ℕ} (hq : Nat.Prime q) (h : Valid q k g s y) :
    Offer q k g s := by
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  have eq : (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 z.m = W := by
    rw [hz.2,Nat.geomSum_eq (show 2 ≤ 11 by decide)]
  obtain ⟨cz,hd,cw,hp⟩ := h
  exact ⟨z.m,W/(11^s*q),hz.1,cz,eq.trans (Nat.mul_div_cancel' hd).symm,cw,
    by rw [eq]; exact (hit_iff hq).mp hp⟩

theorem two_lengths {q d a t : ℕ} (hd : 0 < d) (hq : ¬ q ∣ d) :
    ∃ s < 2*d, d ∣ a+(s+t)+1 ∧ ¬q ∣ a+(s+t)+1 := by
  let s := d-1-(a+t)%d
  have hr := Nat.mod_lt (a+t) hd
  have hs : s < d := by unfold s; omega
  have dd : d ∣ a+(s+t)+1 := by
    refine ⟨1+(a+t)/d,?_⟩
    have := Nat.mod_add_div (a+t) d
    rw [mul_add,mul_one]
    unfold s
    omega
  by_cases h : q ∣ a+(s+t)+1
  · refine ⟨s+d,by omega,?_⟩
    rw [show a+(s+d+t)+1 = a+(s+t)+1+d by omega,Nat.dvd_add_right h]
    exact ⟨dvd_add dd (dvd_refl _),hq⟩
  exact ⟨s,by omega,dd,h⟩

def Full (q k d : ℕ) (codes : List ℕ) : Prop :=
  0 < d ∧ ¬q ∣ d ∧ q ∣ (11^d-1)/10 ∧
  ∀ s : Fin (2*d), Valid q k d s.val (codes.getD s.val 0)

instance (q k d : ℕ) (codes : List ℕ) : Decidable (Full q k d codes) := by
  unfold Full; infer_instance

theorem full_use {q k d a b : ℕ} {codes : List ℕ}
    (hq : q.Prime) (hne : 11 ≠ q) (h : Full q k d codes) (hk : k ∣ b+2) :
    Realized (11^a*q^b) := by
  obtain ⟨hd,hn,hg,hall⟩ := h
  obtain ⟨t,ht⟩ := exists_level b hq
  obtain ⟨s,hs,dv,ok⟩ := two_lengths (a:=a) (t:=t) hd hn
  have e : q ∣ ∑ i ∈ range d,(11:ℕ)^i := by
    rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
    exact hg
  exact use_offer hq hne (valid_offer hq (hall ⟨s,hs⟩)) ht hk dv (.inr ⟨e,ok⟩)

/-- A fixed total shift h is valid when q does not divide the new length. -/
theorem fixed_use {q k g h t a b y : ℕ} (hq : q.Prime) (hne : 11 ≠ q)
    (cert : Valid q k g (h-t) y) (le : t ≤ h)
    (hx : g ∣ a+h+1) (hy : k ∣ b+2) (hY : AtLevel q (b+2) t)
    (hd : q ∣ (11^g-1)/10) (hu : ¬q ∣ a+h+1) :
    Realized (11^a*q^b) := by
  have e : q ∣ ∑ i ∈ range g,(11:ℕ)^i := by
    rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
    exact hd
  refine use_offer hq hne (valid_offer hq cert) hY hy ?_ (.inr ⟨e,?_⟩) <;>
    rw [Nat.sub_add_cancel le] <;> assumption

theorem first {q a b z : ℕ} (hq : q.Prime) (gt : 11 < q)
    (hq1 : q ≡ 1 [MOD 11]) (hsize : ¬ q ∣ 28)
    (hd : q ∣ (11^28-1)/10) (c0 : Valid q 2 28 0 0) (c1 : Valid q 2 28 28 z)
    (hx : 28 ∣ a+1) (hy : 2 ∣ b+2) (less : ¬22 ∣ b+2) :
    Realized (11^a*q^b) := by
  have ht : AtLevel q (b+2) 0 := by
    have cp : Nat.Coprime 11 (∑ i ∈ range (b+2),q^i) :=
      (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr (fun h => by
        have dv := ((geom_congr_one hq1 (b+2)).dvd_iff (dvd_refl 11)).mp h
        omega)
    exact ⟨_,by rw [pow_zero,one_mul],cp.mul_left
      (hq.coprime_iff_not_dvd.mpr (not_dvd_S q (b+1) hq))⟩
  by_cases du : q ∣ a+1
  · have ok : ¬q ∣ a+28+1 := by rwa [add_right_comm a 28 1,Nat.dvd_add_right du]
    exact fixed_use (h:=28) hq gt.ne c1 (by decide) (by omega) hy ht hd ok
  · exact fixed_use (h:=0) hq gt.ne c0 (by decide) (by omega) hy ht hd (by simpa)

/-- At lower levels both 14 and 28 are possible. -/
def Middle (q : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | k, t, z::zs => (0 < t ∧ t ≤ 14 ∧ Count q k t ∧
      Valid q k 14 (14-t) z.1 ∧ Valid q k 28 (28-t) z.2) ∧ Middle q (k*11) (t+1) zs

instance midDec (q k t : ℕ) (l : List (ℕ × ℕ)) : Decidable (Middle q k t l) :=
  match l with
  | [] => inferInstanceAs (Decidable True)
  | z::zs =>
    letI := midDec q (k*11) (t+1) zs
    inferInstanceAs (Decidable ((0 < t ∧ t ≤ 14 ∧ Count q k t ∧
      Valid q k 14 (14-t) z.1 ∧ Valid q k 28 (28-t) z.2) ∧ Middle q (k*11) (t+1) zs))

theorem middle_use {q k t a b : ℕ} {l : List (ℕ × ℕ)}
    (hq : q.Prime) (gt : 11 < q) (h14 : q ∣ (11^14-1)/10)
    (h28 : q ∣ (11^28-1)/10) (hn : ¬ q ∣ 14) (hx : 28 ∣ a+1)
    (h : Middle q k t l) (hk : k ∣ b+2) (bad : ¬Realized (11^a*q^b)) :
    k*11^l.length ∣ b+2 := by
  induction l generalizing k t with
  | nil => simpa using hk
  | cons z zs ih =>
    rw [Middle] at h
    obtain ⟨⟨ht,hmax,cnt,low,high⟩,rest⟩ := h
    by_cases more : k*11 ∣ b+2
    · rw [List.length_cons,pow_succ',← mul_assoc]
      exact ih rest more
    have hY := level_of_end hq cnt ht hk more
    exfalso
    apply bad
    by_cases du : q ∣ a+14+1
    · have ok : ¬q ∣ a+28+1 := by
        rwa [show a+28+1 = a+14+1+14 by omega,Nat.dvd_add_right du]
      exact fixed_use (h:=28) hq gt.ne high (by omega) (by omega) hk hY h28 ok
    exact fixed_use (h:=14) hq gt.ne low hmax (by omega) hk hY h14 du

end A162657.Eleven.Arc

/-!
# The geometric period 14 and a first bound for period 28

At order 14 we can always choose one of two multiples, with no
restriction at all on either exponent. At order 28 a short list reduces the
question to two cases. All data are checked by the Lean kernel.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Arc
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def base14 : ℕ :=
  (0x5b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb004660023360119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b0011da008ed80477c023c8021ea008f78047c0023ea011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091d0048f0024800124201121804910024920124a00928804948024a6012580092c80498c024c801266009340049ac044d80226e009378049c0024e4012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b0041dc020f8010810084100422c0211a0108e008488042500212c0109b0084e80427802142010a7008578042c002172010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008970044c0022660113b0089f0045000228a01149008a8004548022b0011 * 2^3200)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def base28 : ℕ :=
  (0x5b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb004660023360119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b0011da008ed80477c023c8021ea008f78047c0023ea011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091d0048f0024800124201121804910024920124a00928804948024a6012580092c80498c024c801266009340049ac044d80226e009378049c0024e4012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b8041f00210201082008458042340211c010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008970044c0022660113b0089f0045000228a01149008a8004548022b0011 * 2^3200)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def bank14 : List ℕ :=
  [0x400002002010320081f00411c020b2010630083e8042480214a010be008750045640231c011cf008ee00479c023f0012000091b8048e40249e0126b0093a804a0802524012930094d804a7c02544012a500955804ab802562012b50095b004ae00657c032c3,
   0x200001001008190040f80208e01059008318041f402124010a50085f0043a8021dc01159008c700473c023b8011e7008fa0047e002400012310091b8048e40247c012450092780495c024ca0126b0093a804a0802524012930094d804a7c02544012a500954004aac0255c012b10095a804ad802570032bd02160024b0406584032c304162820b182a58e232c8,
   0x400002002010320081f00411c020b2010630083e8042480214a010be008750043b8022b20118e008e7804770023ce011f5008fc0047f0024000122c009188048dc024720124f0092b8049ac024ea0128200949004a4c0252c0129b0094f804a880254a012ab00957004ac40256a012b60095c00caf408580032c201961820b142a58e1c2c8,
   0x400002002010320081f00411c020b2010630083e8042480214a010be00875004564022cc0118e008e7804770023ce011f80090000481c0246e01239009278049ac024ea0128200949004a4c025280129b0094f804a880254a012ab00957004ac40256a012b60095c010af802582182c8,
   0x800004004020640103e0082380415c020b2010630083e8042480214a010aa0085f0043a8022b201166008c70047380239e011dc008f38047e0023f801200009160048dc0247201245009278049ac024ea0128200949004a4c0252c0129b0094f804a880254a012a700955804ab802562012b50095b004ae00857c012c104962820b182c58e1c2c8,
   0x200001001008190040f80208e01059008318041f402124010a50085f0043a8021dc01159008b300463802332011cf008ee00479c023f0011fc009000048b00246e012390092780495c024d20126b0093a804a0802524012930094b004a6c0253e012a200952804aac0255c012b10095a804ad80256e012b80215f010b0002582022c304962824b182a58e1c2c8,
   0x800004004020640103e0082380415c020b2010630083e8042480214a010aa0085f0043a8022b201166008c70046e40239c011cf008ee00479c023f0011fc009000048b00246e01239009278049a4024d60127500941004a4802526012940094b004a6c0253e012a200952804a9c02556012ae00958804ad40256c012b70095c010af802582022c303162824b182c58e1c2c8,
   0x800004004020640103e0082380415c020b2010630083e8042480214a010aa0085f0043a8022b201166008c70047380239e011dc008f38047e0023f801200009160048dc024720124f009348049ac024ea0128200949004a4c0252c0129b0094f804a880254a012a700955804ab00255c012b10095a804ad80256e012b80095d810af802582022c304962824b182c58e1c2c8,
   0x1000008008040c80207c010470082c80418c020fa01092008528042f8021d4010ee008ac8045980231c01199008e7804770023ce011f5008fc0047f0024000122c0091b8048e40248a0124f009358049d4025040129200949804a500252c0129b0094f804a880254a012a800955804ab802562012b40095a804ad802570012bb0195e810af808580012c104962820b181658e1c2c8,
   0x1000008008040c80207c010470082c80418c020fa01092008528042f8021d4010ee00886004564022cc0118e008cc80473c023b8011e7008fa8047e002400012370091c80493c024d60127500941004a4802526012940094b804a6c0253e012a200952804aa002552012ab00956004ab802562012b40095a804ad802570012bb0195e810af808580012c10496282cb181658e262c8,
   0x400002002010320081f00411c020b2010630083e8042480214a010be008750043b8022b201166008c70046640239e011dc008f38047d4023f0011fc009000048b00246e012390092280493c024d60127500941004a4802526012940094b004a6c0253e012a200952804aa002552012ab00956004ab802562012b40095a804ad802570012bb0195e810af808580012c104962820b181658e1c2c8,
   0x1000008008040c80207c010470082b804164020c60107d0084900429402154010be008750043b8022b201166008c70046640239c011cf008ee00479c023ea011f8008fe00480002458012310091b8048e40249e01269009358049d4025040129200949804a500252c0129b0094f804a880254a012a700954004aa402556012ac00957004ac40256a012b60095b804ae002576032bd0215f010b0002582022c304162824b182c58e1c2c8,
   0x800004004020640103e00823804164020c60107d008490042940217c010ea00877004564022cc0118e008cc8046e80239e011dc008f38047c8023ea011f8008fe00480002458012310091b8048e40249e01269009358049d4025040129200949804a500252c0129b0094f804a8802546012a500954004aa402556012ac00957004ac40256a012b60095b804ae002576032bd0215f010b0002582022c304162824b181c58e1c2c8,
   0x400002002010320081f00411c020b2010630083e8042480214a010be008750044a80226601147008ac8045980231c011ba008e7804770023ce011f2008fa8047dc023f0012000091b8048e40249e01269009358049d4025040129200949804a50025360129f00951004a8c0254a012a900955804ab00255c012b10095a804ad80256e012b80095d810af802582022c304962824b181c58e272c8,
   0x800004004020640103e00823804164020c60107d008490042940217c010ea008790044cc022b201166008bc80463802374011cf008ee00479c023e4011f5008fc0048000246e01239009278049a4024d60127500941004a2802524012930094a004a6c0253e012a200951804a9402552012ab00956004ab802562012b50095b004adc02570012bb0215f004b0404584022c304962824b181c58e1a2c8,
   0x800004004020640103e00823804164020c60107d008490042940217c010ea008770044cc022b201166008c70046640239e011dc008f38047d0023ea011f8008fe004800024500122c009188048dc024720123e0092280493c024ca0126b0093a804a08025140129200949804a500252c0129b0094e004a7c02544012a500954004aa402556012ac00957004ac40256a012b60095b804ae002576032bd0215f010b0012582022c204162820b182658e1c2c8,
   0x800004004020640103e00823804164020c60107d008490042940217c010ea00899804564022cc0118e008e7804770023c8011e7008f68047d4023f0011fc009000048a002458012370091c80493c024d20126b009380049d4025040128a00949004a4c02528012960094d804a700253e012a200952804aa402556012ac00957004ac40256a012b60095b804ae002576042be0115f804b0404584092c304962824b182658e1c2c8,
   0x800004004020640103e00823804140020b201063008380041f4020fc01089008490042680214a010bd0085f00432c021b4010ea008770044000229e01155008ac804584022cc0118a008c70046640239e011d0008ee00479c023ea011f6008fc0048000244e0122d0091b8048e40249e012540092d80499c024d20126a009358049d4024f20128000941004a100250c0128a00949004a4c02528012990094d004a6c0253c0129f00951004a940254e012a800954804aa802556022ae00957804ac402564012b30095a010ad40256c012b70095c008ae404574022bb0195e018af40857c062bf02160014b0404584062c30796284cb184458eb32c8,
   0x40000200201029008190040dc0207c0104700828004164020c201063008378041f4021080108b0084900426802144010a50085e8042f8021b4010ea0088000448802246011330089b80453c022b201166008b98045e8023140118e008d10046fc0239e011d0008e8804770023c6011e7008fa8047e0023f8012000090a8048b00246e0123900927804948024a801267009350049ac024ea012770093c804a00025040128700949004a4c02528012960094b804a68025360129f00951004a9402550012a900955804ab00455c012b10095b808ae004572022bb0315e010af40857c032bf05160018b040c584062c30796284cb188a58e392c8,
   0x200001001008110040a002064010380081f00411c020b20105a008318041c0020fa010920084e0042940215a010be008658043a80222a0113000899804564022cc0118a008c700466802366011cf008e8004770023ce011e9008f50047c0023ea011f80090000488c0246e012390092580493c024a801269009350049ac024e8012750093c804a04025040128400945004a4802526012940094d804a7c02544012a500953004aa402556012ac01157004ac40456a022b60095c008ae402574012bb0195e008af40857c062bf01960014b040a584032c30c16284cb183c58e302c8,
   0x100000800804088020640103e00823804128020a0010580082c804168020c60106c0083e80421002124010a50085e0042f8021a0010d30086d0043a8021dc01128008950044c00226601147008a600453c022b201173008bd8046380233001199008d98046fc0239e011d0008ee00479c023d2011ea008f68047c0023ea011f7008fc0048000243401223009168048dc024720124f0092d80499c024d6012750093e804a08025100129200949804a500252e0129b0094f804a8802548012a500954004aa402556012ac01157004ac404566022b50115b004adc02570022ba0115d810af40c57c042bf02160014b040c584092c30c16283cb184458e772c8,
   0x80000400402044010320081f00411c020b20105a008318041ac020e0010790083e80424802126010a50085f00432c021c2010ea008770043e00226001133008ab804564022cc01184008c680463802332011bf008e7804740023b8011e7008f50047c0023ea011f6008fc0048000246e0123900927804940024d20126b0093a8049e4024f40127f00941004a3002524012930094a004a68025360129f00951004a940254c012a900955804ab00455c022af00958804acc0856a022b60095c008ae404574012bb0195e010af40857c062bf02160014b0402584032c30c162860b183058e462c8,
   0x40000200201022008140040c8020700103e00823804160020b20105a008318041c0020f40107d008490042680214a010ad0085e8042f802196010e7008750044c0022660114c008ac804638023280119a008d98046e80237e011cf008e8004770023ce011e9008f50047c0023e4011f5008fc0048000243401223009140048dc024720124b00927804950024d6012750093c804a08025080128a00947804a48025260129b0094e004a7c02544012a500954804aac02558022ae00958804ad00456a022b60095b804ae004572012bb0195e010af40c57c062bf01960014b040a584062c30c162810b187658e302c8,
   0x40000200201022008190040f80208e010580082c804168020c6010700083e80424802144010a50085f00432002196010cd0086f804388021d4010ee0088d80448802260011330089a0044dc0229801159008b10045e8022fc0118a008c700466402374011bc008df80473c023a0011d1008ea004758023b8011e4008f38047a8023da011f0008f90047d4023f0011fc00900004844024340122c0091b8048e4024920124d0092700493c024a401262009348049a8024d6012700093a8049f8025040128f00949004a4c02528012960094d804a7c02544012a300952004a940254c012a900955804ab00455c012af00958804acc0256a022b60115c004ae402574012bb0195e010af40c57c062bf02160018b0412584092c30c16284cb18b258e392c8,
   0x2000010010080f8040880205a0102f008180040c80207c0104200823804144020ac010580082c804168020bc01063008338041c0020fa010870084900424c02134010a5008540042d80217a010be0086580436c021c2010ea008770044480222801130008998044d4022880114a008a6004538022b201170008ba8046200231a0118e008cc8046840236a011b8008dd0046fc0239e011d0008ee00479c023d4011f0008f90047d0023ea011f8009000048080240e012170090d0048900246e012390091f0049140249e012520092d004970024c001265009338049a4024d6012750093c8049ec024fe0128200943004a2802524012930094d804a740253e012a200951804a940254e012a800954804aa802556022ae00958004ac404564012b30115a004ad40456c012b70095c008ae404574012bb0215e010af40c57c062bf02160024b0406584062c30c162860b189458eb32c8,
   0x40000200201022008190040dc0207c0104700828004160020b20105a008318041f40211201092008498042680214a010bd0085f004340021b4010ea008770044940226001133008a600453c022aa01159008b88046380233001199008d100473c023a0011dc008f38047b0023e0011f4008fa8047d8023f0012000090d0048dc024720123e00927804950024b601265009338049ac024ea012790093d004a080250c0128a00949004a4c0252a0129a0094d804a780253e012a200952804a9802550012a900955804ab00455c012af00958004ac402564012b30095a010ad40456c022b70095c008ae408574012bb0195e00caf40c57c042bf02160024b040a584062c30c162860b188a58eb32c8,
   0x40000200201022008168040c0020640103e0082100411c02094010580082c804168020c60106c008380041f402124010a50085e0042f802196010d3008708043a8021dc0111b008940044a802260011330089a0045100228e0114c008ac8045f8023100118a008c700466402370011ba008df80473c023a0011dc008f38047a8023e0011f2008fa8047d8023ee011f80090000486802448012370091c80493c024b801267009348049a8024d6012750093c804a08025140128d00949004a4c025280129a0094d804a780253e012a200951804a940254c012a800954804aac02558022ae00957804ac40856a012b60095b804ae004572022ba0095d814af00857a062be0315f810b0012584032c30c16284cb189458e772c8,
   0x4000020020101f008110040a40205e010320081b0040dc0207c0104700828004144020ac010590082d004178020c201063008338041f402108010870084580424802126010a5008540042d80217c010cf00868004368021b6010ea008890044500224601130008998044d4022940114e008a7804564022bc01170008b88045cc022ea01184008c700465802330011a1008d10046d40237e011cf008e800476c023b8011e3008f38047a8023d8011ed008f80047d0023ea011f6008fc0047fc02400012020090b8048dc024720123e0092280493c024a40125a0093280499c024d20126b0093a8049e4024f60128000941004a180250e0128d00949004a4c02528012970094d004a6c0253a0129f00951004a940254e012a800954804aa802556012ac01157008abc04560022b101159004ad00856a012b60095c008ae408574012bb0215e010af40a57c042bf05160024b040c584092c30c162860b188a58e8f2c8]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def early14 : List (ℕ × ℕ) :=
  [(0x800004004020fa010d0008950044cc0228e01159008b300466002372011cf008fa8047dc0246e012690093a804a0802514012910094a004a6c0253e012a200954804ab80256c012b70095c004aec02578042be0215f804b0404584032c303162824b181258e272c8,
     (0x58008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119b008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011c9008e5804730023a0011d8008ed00476c023be011e4010f50047bc023e0011f5008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048e802478012400092100890c024880124900925004944024a4012530092c004964024c601264009330049a0024d60226c011370049bc024e0012720093a0049d4064ec012770093d0049ec024fc0127f00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b0041dc020f80107d00840804208021160108d0084700424402128010960084d8042740213c010a1008538042bc02160010b900868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c01122008918044b802260011330089d8044f80228001145008a4804540022a4011 * 2^3200)),
   (0x2000010010083e8042940226601159008b300473c023ce011f5008fc004800024500123700941004a1802514012940094d804a7c02544012a900957004ac80256c012b70095c004aec02578012bd0215f004afc04584032c304962814b182658e1d2c8,
     (0x58008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119b008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011c9008e5804730023a0011d8008ed00476c023be011e4010f50047bc023e0011f5008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c80498c024c801266009340049ac044d80226e009378049c0024e4012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b0041dc020f8010810084100422c0211a0108e008488042500212c0109b0084e80427802142010a5008538042bc02160010b900868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c01122008918044b802260011330089d8044f80228001145008a4804540022a4011 * 2^3200)),
   (0x2000010010081f00411c020c60107d008528043a80225201133008ac80463802372011bf008e780479c023da011f5008fc0048000246e012390092680493c024ea0127e00941004a18025140129100949004a4c025360129f00951004aa402558012ae00958804ac80256a012b60095c004aec02578042bd0195f008afc04584092c303162810b182258e1f2c8,
     (0x58008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119b008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011c9008e5804730023a0011d8008ed00476c023be011e4010f50047bc023e0011f5008fb0047e8023f6021fe008ff804800024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c601264009330049a0024d60226c011370049bc024e0012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b0041dc020f8010810084100422c0211a0108e008488042500212c0109b0084e80427802142010a5008538042bc02160010b900868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c01122008918044b802260011330089d8044f80228001145008a4804540022a4011 * 2^3200)),
   (0x400002002010320081f00411c020b2010630083e8042480214a010be008750043b80226601159008b300463802332011cf008ee00479c023ea011f8009000048dc024720124f0092b8049a4024d60127500941004a4802526012940094d804a7c02544012a500954004aa402556012ae00958804ad00256a012b60095b804ae002576032bd0215f010b0002582022c304962824b182a58e1a2c8,
     (0x52008ac00456c022b801168008b90045dc022f40117c008be804614023120118b008c80046540232c01198008cd80467002350011a9008d68046c402368011b7008df8047040238a011c7008e480472c02398011d0008ec004768023b6011df008f200479c043d4011ef008f80047d4023ec011fa008fd8087f8023fe0120100902004818024100120b0090600484802430012190090d8048780244001228009198048d80446e0123c00920004908044860124400924804928024a20125200929804960024b201264009330049a0024d60226c011370049bc024e0012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404802028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a01043008220041140208c0104b0082a804168020b60105c008308041a4020da01071008390041d8020ee0107c00840804208021160108d0084700424402128010960084d8042740213c010a10085280429c0215e010b00085c804340021ac010d90086e804378021ca010e9008780043d4021ec010f90087e8043f80220201108008880044700223a0111e0089100448c0225c01130008998044ec0227c01140008a2804524022a0011 * 2^3200)),
   (0x1000008008040bc020640103e00823804164020c6010670083e8042480214a010a80085f0043a8021e401133008ac804598022f20118e008df80473c023b8011e7008fc00480002404012370091c8049140249a0124f009290049ac024ea0127e00941004a48025260129b0094f804a880254a012a900955804ab00255c012b10095a004ad40256c012b80095d810af40857c012c104962820b182258e1a2c8,
     (0x50008a9004560022b60115c008b40045c8022ee0117a008be0045f40230a01189008c58046400232a01196008cc00466c02338011a8008d48046b402362011b4008db8046fc02382011c5008e380472402396011cc008e8004760023b4011db008ef804790023ce021ea008f78047c0023ea011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091e00490002484022430092200492402494012510092900494c024b00125900932004998024d00126b011360089b8024de012700093a0049d4064ec012770093d0049ec024fc0127f00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404802028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a01043008220041140208c0104b0082a804168020b60105c008308041a4020da01071008390041d8020ee0107c0083e804204021040108b0084680423802122010940084b00426c0213a0109e008508042940214e010af008580042e4021a0010d60086c804374021bc010e5008748043c0021ea010f60087c8043f4021fc0110100884004440022380111d0088f004488022460112e008980044cc022760113e008a000451402292011 * 2^3200))]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def early28 : List ℕ :=
  [(0x5b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb00466002338011a8008d48046b402362011b4008db8046fc02382011c5008e380472402396011cc008e8004760023b4011db008ef804790043d4011ef008f80047d4023ec011fa008fd8087f8023fe0120100902004818024100120b0090600484802430012190090d8048780244001228009198048d80446e0123a0091e00490002484022430092200492402494012510092900494c024a8012580092c80498c024c801266009340049ac044d80226e009378049c0024e4012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b8041f00210201082008458042340211c010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008970044c0022660113b0089f0045000228a01149008a8004548022b0011 * 2^3200),
   (0x5b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb004660023360119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b0011da008ed80477c023c8011e7010f50047bc023e0011f5008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c80498c024c801266009340049ac044d80226e009378049c0024e4012740093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f402086010440082280411802096010550082d00416c020b801061008348041b4020e2010720083b8041f00210201082008458042340211c010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008970044c0022660113b0089f0045000228a01149008a8004548022b0011 * 2^3200),
   (0x52008ac00456c022b801168008b90045dc022f40117c008be804614023120118b008c80046540232c01198008cd80467002350011a9008d68046c402368011b7008df8047040238a011c7008e480472c02398011d0008ec004768023b6011df008f20087a8023de011f0008fa8047d8023f4011fb010ff0047fc024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c601264009330049a0024d60226c011370049bc024e0012720093a80c9d8024ee0127a0093d8049f8024fe0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x400c0200a0100a008090040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f40207e01043008220041140208c0104800825804154020b40105b0082e004184020d20106d008388041c8020ee0107c00840804208021160108d0084700424402128010960084d8042740213c010a1008538042bc02160010b40085c804340021ac010d90086e804378021ca010e9008780043d4021ec010f90087e8043f80220201108008880044700223a0111e0089100448c0225c01130008998044ec0227c01140008a2804524022a0011 * 2^3200),
   (0x50008a9004560022b60115c008b40045c8022ee0117a008be0045f40230a01189008c58046400232a01196008cc00466c02338011a8008d48046b402362011b4008db8046fc02382011c5008e380472402396011cc008e8004760023b4011db008ef804790043d4011ef008f80047d4023ec011fa008fd8087f8023fe0120100902004818024100120b0090600484802430012190090d8048780244001228009198048d80446e0123c00920004908044860124400924804928024a20125200929804960024b20126300932004998024d00126b011360089b8024de01270009390049d0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404802028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a0103f008218041100208a0104600825804154020b40105b0082e004184020ca01069008368041c4020e4010770083e004204021040108b0084680423802122010940084b00426c0213a0109e0085080429c0215e010b00085a0042e4021a0010d60086c804374021bc010e5008748043c0021ea010f60087c8043f4021fc0110100884004440022380111d0088f004488022460112e008980044cc022760113e008a000451402292011 * 2^3200),
   (0x49008a8004548022b00115b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb004660023360119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b0011da008ed80477c023c8021ea008f78047c0023ea011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091e00490002484022430092200492402494012510092900494c024b00125900931804990024cc01268009358089b0044dc0126f009380049d4064ec012770093d0049ec024fc0128000942004a180450e0328800945004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404802028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a01043008220041140208c0104b0082a804168020b60105c00830804194020d20106d008388041c8020ee010780083e004204021040108b0084680423802122010940084b00426c0213a0109e0085080429c0215e010b00085a0042e402174010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008970044c0022660113b0089f0045000228a011 * 2^3200),
   (0x45008a4804540022a401158008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b0011da008ed80477c023c8021ea008f78047c0023ea011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091e00490002484022430092200492402494012510092900494c024b00125900931804990024cc01268009358089b0044dc0126f009380049c8024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404802028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a01040008218041100208a0104600825804154020b40105b0082e004184020ca01069008368041c4020e4010770083c0041f00210201082008458042340211c010910084a004258021360109d0084f0042840214e010af008580042d002172010ba00868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c01122008918044b802260011330089d8044f802280011 * 2^3200),
   (0x40008a2804524022a001152008ac00456c022b801168008b90045dc022f40117c008be804614023120118b008c80046540232c01198008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011c9008e5804730023a0011d8008ed00476c023be011e4010f50047bc023e0011f5008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c804990024cc01268009358089b0044dc0126f009380049d0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x10030080280402802024010140080b00405c0204001021008110040980204e01029008150040ac02058010340081a8040e4020780103d008218041100208a0104600825804130020aa0105a0082d804170020bc01061008348041b4020e2010720083b8041f00210201082008458042340211c01090008488042500212c0109b0084e80427802142010a7008578042c002168010b900868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c011220089180449c0225c01130008998044ec0227c011 * 2^3200),
   (0x3e008a00045140229201150008a9004560022b60115c008b40045c8022ee0117a008be0045f40230a01189008c58046400232a01196008cc00467002350011a9008d68046c402368011b7008df8047040238a011c7008e480472c02398011d0008ec004768023b6011df008f20087a8023de011f0008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c804990024cc01268009358089b0044dc0126f009380049d0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x10030080280402802024010140080b00405c0204001021008110040980204e01029008150040ac02058010340081a8040e4020780103d0081f80410c02088010450082300412c02098010550082d00416c020b80105e00830804194020d20106d008388041c8020ee0107c00840804208021160108d0084700424402128010960084d8042740213c010a1008538042bc02160010b40085c804340021ac010d90086e804378021ca010e9008780043d4021ec010f90087e8043f80220201108008880044700223a0111e0089100448c0224e0112e008980044cc02276011 * 2^3200),
   (0x3b0089f0045000228a01149008a8004548022b00115b008ae0045a0022e401177008bd0045f0022fa01185008c480462c0232001195008cb00466002338011a8008d48046b402362011b4008db8046fc02382011c5008e380472402396011cc008e8004760023b4011db008ef804790043d4011ef008f80047d8023f4011fb010ff0047fc024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c801266009340049ac044d80226e009378049c0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x10030080280402802024010140080b00405c0204001021008110040980204e01029008150040ac02058010340081a8040e4020780103d008218041100208a0104600825804130020aa0105a0082d804170020bc01061008328041a4020da01071008390041dc020f00107c00840804208021160108d0084700424402128010960084d8042740213c010a1008538042bc02160010b40085c8042e8021a0010d60086c804374021bc010e5008748043c0021ea010f60087c8043f4021fc0110100884004440022380111d0088f0044880224601127008970044c002266011 * 2^3200),
   (0x330089d8044f80228001145008a4804540022a401158008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02392011cb008e6004740023b4011db008ef804790043d4011ef008f80047d8023f4011fb010ff0047fc024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c801266009340049ac044d80226e009378049c0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x8018040140201401012008098040500202c01017008100040840204401026008138040a4020540102b008160040d00206a010390081e0040f40207e01043008220041140208c0104b00826004154020b40105b0082e004178020c201065008348041b4020e2010720083b8041f00210201082008458042340211c010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008728043a4021e0010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008938044b802260011 * 2^3200),
   (0x30008998044ec0227c01140008a2804524022a001152008ac00456c022b801168008b90045dc022f40117c008be804614023120118b008c80046540232c01198008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011cb008e6004740023b4011db008ef804790043d4011ef008f80047d8023f4011fb010ff0047fc024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c801266009340049ac044d80226e009378049c0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x80180401402014010100080900404c02028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040f00207a0103f008218041100208a0104600825804130020aa0105a0082d804170020bc01061008328041a4020da01071008390041dc020f8010810084100422c0211a0108e008488042500212c0109b0084e80427802142010a7008578042c002168010b900868004358021b2010dd0086f004394021d2010f00087a8043d8021f2010fd0087f00440402210011100088e0044740223c011220089180449c0225c011 * 2^3200),
   (0x330089d8044f80228001145008a4804540022a401158008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02396011cc008e8004768023b6011df008f20087a8023de011f0008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c804990024cc01268009358089b0044dc0126f009380049d4064ec012770093d0049ec024fc0128000942004a180450e0328800945804a300251a0128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x10030080280402802020010110080900404c02028010160080b80408002042010220081300409c020520102a008158040b002068010350081c8040ec020780103d008218041100208a0104600825804130020aa0105a0082d804170020bc01061008348041b4020e2010720083a0041dc020f8010810084100422c0211a0108e008488042500212c0109b0084e80427802142010a7008578042c002168010b900868004358021b2010dd0086f004394021d2010f50087b0043e4021fa010fe00880804420022200111c0088e8044780224401123008938044b802260011 * 2^3200),
   (0x3e008a00045140229201150008a9004560022b60115c008b40045c8022ee0117a008be0045f40230a01189008c58046400232a01196008cc00467002350011a9008d68046c402368011b7008df8047040238a011c7008e5804730023a0011da008ed80477c023c8021ea008f70047bc023e0011f6008fd0047ec043fc011ff009008048100240c012080090580483002424012180090c80486c0243c01220009140048cc0246c022370091e0048f4024800124201121804910024920124a00928804948024a6012580092c804990024cc01268009358089b0044dc0126f009380049d4064ec012770093d0049ec024fc0128000942004a180450e0328800945804a300251a0128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404002024010140080b00405c0203a01020008108040880204c01027008148040a8020560102c0081a0040d4020720103b0081e0040f4020860104400822804118020960104c0082a804168020b60105c0082f004184020d20106d008388041c8020ee0107c00840804208021160108d0084700424002122010940084b004264021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008748043d4021ec010f90087e8043f80220201108008880044700223a0111e0089100448c0224e0112e008980044cc02276011 * 2^3200),
   (0x3e008a00045140229201150008a9004560022b60115c008b40045c8022ee0117a008be0045f40230a01189008c58046400232a01196008cc0046700234e011a8008d48046b402362011b4008db8046fc02382011c5008e380472c02398011d0008ed00476c023be011e4010f50047b8023de011f0008fb0047e8023f6021fe008ff80480402408012060090400482c02418012120090c004864024360121e009100048a002466012360111b8048f0024800124201121804910024920124a00928804948024a6012580092c804990024cc01268009358089b0044dc0126f009380049d4064ec012770093d0049ec024fc0128000942004a180450e0328800945804a300251a0128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x2006010050080500404002024010140080b00405c0203a01020008108040880204c01027008148040a8020560102c0081a0040d4020720103c0081e8040fc020860104400822804118020960104c0082a804168020b60105c0082f004184020ca01069008368041c4020e4010770083e004204021040108b0084680423802120010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008748043d4021ec010f90087e8043f8022020110800888004458022380111d0089100448c0224e0112e008980044cc02276011 * 2^3200),
   (0x30008998044ec0227c01140008a2804524022a001152008ac00456c022b801168008b90045dc022f40117c008be804614023120118b008c80046540232c01198008ce0046a002352011ad008d88046d00236e011bf008e08047140238e011cb008e6004740023b4011db008ef804790043d4011ee008f78047c0023f4011fb010ff0047fc024020120400903004820024160120c00909004860024320121b0090f00488002450012330091b0088dc02478012400092100890c024880124900925004944024a4012530092c004964024c801266009340049ac044d80226e009378049c0024ea032760093b8049e8024f60127e00940004a100250c0228701944004a2c025180128e01147804a4004522012950094b808a60025320229a0094d80ca700253a0129e0094f804a8402544022a30095200ca940654c042a700954014aa402554022ab02956008ab40455c032af01158008ac404564042b30215a010ad40c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x801804014020140100e0080800404402024010140080b00405c0204001021008110040980204e01029008150040ac02058010340081a8040e4020760103c0081e8040fc020860104400822804118020960104c0082a804168020b60105c0082f004184020d20106d008388041c8020e8010770083e004204021040108b0084680423802120010910084a004258021360109d0084f0042840214e010af008580042d002172010d00086b004364021ba010de008748043d4021ec010f90087e8043f8022020110800888004458022380111d0089100448c0225c011 * 2^3200),
   (0x330089d8044f80228001145008a4804540022a401158008ad804570022d001172008bb8045e8022f80117d008c28046240231601190008ca804658023300119c008d40046a40235a011b1008da0046dc0237e011c1008e280471c02396011cc008e8004768023b6011df008f20087a8023dc011ef008f80047e8023f6021fe008ff80480402408012060090400482c02418012120090b004860024320121b0090f00488002450012330091a8048d80446e0123c00920004908044860124400924804928024a20125200929804950024b00125900932004998024d00126b011360089b8024de012700093a80c9d8024ee0127a0093d8049f8025000128400943008a1c065100128b00946004a380451e0129001148804a540252e022980094c804a6c065380129d0094f004a7c02542012a201151804a900654a032a602153804aa00a552012aa01155814ab00455a022ae01957808ac004562022b202159810ad00c56c062b70095c004ae40c574042bb0415e010af41057c092bf05160034b0416584162c318962924b192258f9d2c8 * 2^0 +
      0x801804014020140100e0080800404802028010160080b8040740204001021008110040980204e01029008150040ac02058010340081a8040e4020760103c0081e80410c02088010450082300412c02098010540082a804168020b60105c008308041a4020da01071008390041dc020f8010810084100422c0211a0108e0084800424402128010960084d8042740213c010a1008538042bc02160010b40085c804340021ac010d90086e804378021d2010f50087b0043e4021fa010fe0088080442002220011160088e0044740224401123008970044c002264011 * 2^3200)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem high14 : Full 1623931 (22*11^5) 14 bank14 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem mid14 : Middle 1623931 22 1 early14 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem initial :
    Valid 1623931 2 28 28 base14 ∧ Valid 1623931 2 28 0 0 ∧
    Valid 55527473 2 28 28 base28 ∧ Valid 55527473 2 28 0 0 := by decide +kernel

theorem pair_1623931 (a b : ℕ) (ha : 28 ∣ a+1) (hb : 2 ∣ b+2) : Realized (11^a*1623931^b) := by
  have hq : Nat.Prime 1623931 := by
    rw [show 1623931 = ArcPrimes.atIndex 180 by decide +kernel]
    exact ArcPrimes.atIndex_prime _
  have gt : 11 < (1623931:ℕ) := by decide
  by_contra bad
  obtain ⟨c1,c0,_⟩ := initial
  by_cases firstEnd : 22 ∣ b+2
  · have d := middle_use hq gt (by decide +kernel) (by decide +kernel) (by decide) ha mid14 firstEnd bad
    rw [show early14.length = 5 by decide +kernel] at d
    exact bad (full_use hq gt.ne high14 d)
  exact bad (first hq gt (by decide) (by decide) (by decide +kernel) c0 c1 ha hb firstEnd)

def Single (q : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | k, t, z::zs => (0 < t ∧ t ≤ 28 ∧ Count q k t ∧
      Valid q k 28 (28-t) z) ∧ Single q (k*11) (t+1) zs

instance singleDec (q k t : ℕ) (l : List ℕ) : Decidable (Single q k t l) :=
  match l with
  | [] => inferInstanceAs (Decidable True)
  | z::zs =>
    letI := singleDec q (k*11) (t+1) zs
    inferInstanceAs (Decidable ((0 < t ∧ t ≤ 28 ∧ Count q k t ∧
      Valid q k 28 (28-t) z) ∧ Single q (k*11) (t+1) zs))

theorem single_use {q k t a b : ℕ} {l : List ℕ}
    (hq : q.Prime) (gt : 11 < q) (h28 : q ∣ (11^28-1)/10)
    (hx : 28 ∣ a+1) (hu : ¬q ∣ a+28+1)
    (h : Single q k t l) (hk : k ∣ b+2) (bad : ¬Realized (11^a*q^b)) :
    k*11^l.length ∣ b+2 := by
  induction l generalizing k t with
  | nil => simpa using hk
  | cons z zs ih =>
    rw [Single] at h
    obtain ⟨⟨ht,hmax,cnt,cert⟩,rest⟩ := h
    by_cases more : k*11 ∣ b+2
    · rw [List.length_cons,pow_succ',← mul_assoc]
      exact ih rest more
    have hY := level_of_end hq cnt ht hk more
    exact (bad (fixed_use (h:=28) hq gt.ne cert hmax (by omega) hk hY h28 hu)).elim

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem mid28 : Single 55527473 22 1 early28 := by decide +kernel

theorem narrow28 {a b : ℕ} (ha : 27720 ∣ a+1) (hb : 2 ∣ b+2)
    (bad : ¬Realized (11^a*55527473^b)) :
    27720 ∣ a+1 ∧ 22 ∣ b+2 ∧ (55527473 ∣ a+29 ∨ 22*11^16 ∣ b+2) := by
  have hq : Nat.Prime 55527473 := by
    rw [show 55527473 = ArcPrimes.atIndex 118 by decide +kernel]
    exact ArcPrimes.atIndex_prime _
  have gt : 11 < (55527473:ℕ) := by decide
  obtain ⟨_,_,c1,c0⟩ := initial
  have d : 22 ∣ b+2 := by
    by_contra h
    exact bad (first hq gt (by decide) (by decide) (by decide +kernel) c0 c1 (by omega) hb h)
  refine ⟨ha,d,?_⟩
  by_cases hu : 55527473 ∣ a+29
  · exact .inl hu
  right
  have div := single_use hq gt (by decide +kernel) (by omega) (by omega) mid28 d bad
  rwa [show early28.length = 16 by decide +kernel] at div

end A162657.Eleven.Arc

/-!
# Using 2^3236 to cover every exponent pair with 11 and 45319

The order of 2 modulo 45319 is 3237. The divisor sum of 2^3236
contributes one copy of 45319 and no 11. A multiplier built out of
the factors of a long sum at 11 and successive divisors of r+1
pays for all other factors. The proof is independent of how the
multipliers were generated.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Wide
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries a 12-bit prime index and a 12-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 24)
    let p := WidePrimes.atIndex (y%4096)
    let e := (y >>> 12)%4096
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 24)
      have hp := WidePrimes.atIndex_prime (y%4096)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _


def combine (x y : Aux) : Aux :=
  if x.m.Coprime y.m then ⟨x.m*y.m,x.w*y.w⟩ else x

def fold : List ℕ → Aux
  | [] => ⟨1,1⟩
  | z::zs => combine (unpack 128 z) (fold zs)

theorem fold_sound (l : List ℕ) :
    0 < (fold l).m ∧ sigma 1 (fold l).m = (fold l).w := by
  induction l with
  | nil => exact ⟨one_pos,isMultiplicative_sigma.map_one⟩
  | cons z zs ih =>
    rw [fold,combine]
    obtain ⟨hp,hw⟩ := sound 128 z
    split_ifs with h
    · exact ⟨mul_pos hp ih.1,by dsimp only; rw [isMultiplicative_sigma.map_mul_of_coprime h,hw,ih.2]⟩
    exact ⟨hp,hw⟩

structure Rule where
  g : ℕ
  s : ℕ
  y : ℕ

def q : ℕ := 45319

theorem pq : Nat.Prime q := by
  rw [show q = ArcPrimes.atIndex 307 by decide +kernel]
  exact ArcPrimes.atIndex_prime _

def Rule.Sound (r : Rule) : Prop :=
  let z := unpack 128 r.y
  (11*q).Coprime z.m ∧ 11^r.s ∣ z.w ∧ (11*q).Coprime (z.w/11^r.s) ∧
  ¬q ∣ (11^r.s-1)/10 ∧ z.m ∣ ((11^r.g-1)/10)*z.w

instance (r : Rule) : Decidable r.Sound := by unfold Rule.Sound; infer_instance

theorem exclude {X : ℕ} (h : Pair.Blocked 11 q X) (r : Rule)
    (hs : r.Sound) : ¬r.g ∣ X+r.s := by
  let z := unpack 128 r.y
  let t := z.w/11^r.s
  let E := z.m*t*(∑ i ∈ range r.s,(11:ℕ)^i)
  obtain ⟨hc,hd,ct,hu,paid⟩ := hs
  have hc' := Nat.coprime_mul_iff_left.mp hc
  have ct' := Nat.coprime_mul_iff_left.mp ct
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  have shift : Pair.Shift 11 r.g r.s E := by
    refine ⟨z.m,t,hz.1,hc'.1,hz.2.trans (Nat.mul_div_cancel' hd).symm,ct'.1,?_,dvd_refl _⟩
    rw [hz.2,Nat.geomSum_eq (show 2 ≤ 11 by decide)]
    exact paid
  have cs : q.Coprime (∑ i ∈ range r.s,(11:ℕ)^i) := pq.coprime_iff_not_dvd.mpr (by
    rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
    exact hu)
  exact fun dv => pq.coprime_iff_not_dvd.mp ((hc'.2.mul_right ct'.2).mul_right cs) (h shift dv)

def Next (M k : ℕ) (l : List Rule) : Prop :=
  0 < k ∧ ∀ j : Fin k, j.val ≠ 0 →
    let r := l.getD (j.val-1) ⟨0,0,0⟩
    r.Sound ∧ r.g ∣ M*k ∧ r.g ∣ M*j.val+r.s

instance (M k : ℕ) (l : List Rule) : Decidable (Next M k l) := by
  unfold Next; infer_instance

theorem step {M k X : ℕ} {l : List Rule} (h : Pair.Blocked 11 q X)
    (hd : M ∣ X) (hl : Next M k l) : M*k ∣ X := by
  obtain ⟨x,rfl⟩ := hd
  apply mul_dvd_mul (dvd_refl _)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  obtain ⟨hr,hg,hj⟩ := hl.2 ⟨x%k,Nat.mod_lt _ hl.1⟩ hn
  apply exclude h _ hr
  refine (dvd_add hj (hg.mul_right (x/k))).trans (dvd_of_eq ?_)
  dsimp only
  rw [add_right_comm,mul_assoc,← mul_add,Nat.mod_add_div]


end A162657.Eleven.Wide

/-!
# Completing the pair (11, 45319)

A finite set of corrections forces divisibility of the first length
by 3603600. The final multiplier has 1770 prime factors. Its two
nontrivial exponents are 3236 at 2 and 755 at 3. All checks run in
the kernel, including the divisibility by the long geometric sum.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
Candidate factors were obtained in part from the Cunningham tables
at https://homes.cerias.purdue.edu/~ssw/cun/index.
-/

namespace A162657.Eleven.Wide
open Finset ArithmeticFunction

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def rules11 : List Rule :=
  [⟨110,10,0x1cc9001c72001b86001a670013ac00137a0011720011430010d100105400104900103400100d003003004002004001017000⟩,
   ⟨99,9,0x1e25001e1c00190f0014d90013ac00131b00131300117200108700105400101f004002004001009000⟩,
   ⟨88,8,0x16d40016300013ac0012bb00117200106200105400103600103400102d00101f00100d004002004001017000⟩,
   ⟨198,18,0x1e25001e1c001ddd001d93001cc8001c0c001bf4001bcf001b19001b15001ace001ac7001a75001a30001a2e001a24001a170019da0019650018ac00186600186200180200179000174900172e0016ff0016fd0016df0016cf0016a400166a0016220015dd00156d0015690015150013ce0013cd0013ca0013ac00139600136100131c0012cb00122d0012230012200011af00118b00117200115f00115c00115700115200114c00114600111d0010e40010c10010c000109b00109a00108500108000107800106e00106600106100105a00105800105400104a00104200103e00103d00103b00103a00103700103400103200103100103000102f00102d00102c00102800102700102300102100102000101f00101900101700101600101400101200101100101000400e00100d00300b00400a00200900400800900700200600900500600300900201300101a000⟩,
   ⟨66,6,2593943350516974970406455295224390703578743914868281344⟩,
   ⟨55,5,2757070337072363198818974594212169569814426000239398912⟩,
   ⟨44,4,6693992540605829864141155928185545723904⟩,
   ⟨33,3,398993047511925093182600403505152⟩,
   ⟨22,2,1159395703965880320⟩,
   ⟨11,1,1417508057641914452⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem valid11 : Next 2520 11 rules11 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def rules2 : List Rule :=
  [⟨16,8,0x19180012bb00122d0010c100106200104200103e00103c00103700103400102c00101f00101600101500101300101100100e00200a001009002006001005006003005002013001017000⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem valid2 : Next 27720 2 rules2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def rules13 : List Rule :=
  [⟨65,5,476748770345652705834896177867657441152239085150368590782698214207488⟩,
   ⟨130,10,0x1e2600137a00114300109b00105b00104900103400101f00100d001007004002004001017000⟩,
   ⟨26,2,68971151361⟩,
   ⟨260,20,0x1e26001e1d001e11001da7001d7a001cf4001c33001b56001b27001b03001a7c001a070019a10018fe00182f0017c50017bf0017b20016fd0016670014e000147c0014530013e70013b100139600137a0012cf0012610011af00118900118600115f0011460011430011140010e30010d20010bd0010b60010b200109d00109b00107b00107200106700106600106400106300106100105b00105300104f00104900104300103e00103b00103900103600103400103100102e00102800102700102300102200102100102000101f00101e00101800101500201400101300101100400f00400e00200d00100c00100b00600a00400900400800900700500600600500800300e00201300108f000⟩,
   ⟨156,12,0x1da7001d7a001d22001cf4001c8c001c59001b56001b27001a070019a10017b200178100176500171f0016b00016670015df0015c800157c0014620013b10013900013790012ce00129b00128b0010bd00109d00109b00106700105800105200104900103400102700102400102200102000101c00101600201500101300201200201100100f00100e00100d00200b00200a001009001008002007001006002005008003009002036001047000⟩,
   ⟨52,4,2492924359641639721465782053251421066579096991839629312⟩,
   ⟨117,9,0x1e47001b77001b56001b270017b200171f0015c800137700132900130e00129900120600106400105c00103400103300102000101e00101c00101600101500101300101100100e00100d00100a001008002007001005005003004002009001047000⟩,
   ⟨13,1,338938099051073754082535446450176⟩,
   ⟨78,6,0x103400102400201500101300101100100d00100a001007001006003003004002009001017000⟩,
   ⟨143,11,0x1d86001d19001ce7001cdd001c30001c2e001bd7001b56001b27001b1d001a850018660017bf0017b20017160016fd0016e800164d0015b20015750014960014040013cd0013ca0013ac00139600137000135d0012cf0012cb0012410012210011c100118700117200115f00114a00114600114100113b0010cc0010b60010b30010b20010a500109b00106700106600106400106100105900105300103b00103400103200102500102300102000101b00101900101600400e00300c00100b00400a00400900400800900700800300900200e001027000⟩,
   ⟨39,3,7411775630520599029380210064440323772416⟩,
   ⟨104,8,0x1b56001b270017b200171f0012bb00106700106200103400102900101f00101600100d003007001005005003004002004001017000⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem valid13 : Next 55440 13 rules13 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def rules5 : List Rule :=
  [⟨25,5,764146016663058420974333246092203703043937523371453332544763564429312⟩,
   ⟨50,10,0x1cf9001c58001b440016870015f800153a00151b00144100137a0012a500122d0011af0011a100119f0011430010e10010db0010c100109500106d00106100104900104200103e00103700103400102c00102900102800102300101600101500101100100d003007002006006003009002013001017000⟩,
   ⟨75,15,0x1d85001c5d001c58001b34001b03001a75001a30001a060018fe0018b60018ac00182f0017e70016b20016930015f90015f800153a00147c00144100143500139b0012b600128c0012210011f50011ce0011af0011ac0011a100119f00118b00115500114a0011460011040010e30010db0010b100109b00109a00109700107b00106600106100105a00104200103e00103900103700103000102f00102800102600102400102300101f00101700101600201500101400101300201200101100101000100e00100d00100b00600a00200900900700500600600500900300900201d001036000⟩,
   ⟨100,20,0x1dc3001daf001d62001d43001cf9001c95001c5e001c58001b44001b03001af2001a7c001a6d0019eb00199b00199000194f0018350017fb0017bf00168700166f0015f800158c00154700153a00151b0014db00147c00144100143000139600137a0013420012cf0012a50012480011ef0011af0011a100119f00118b00117400116a00115f00115c0011550011460011430010e30010e10010db0010a500109b00109500108500107200106d00106600105a00105500105300104f00104a00104900104300104200103e00103d00103300102800102400102300102200102100101f00101900101800101600201500101400201200201100200f00400e00100d00300c00200b00600a0040090020080090070020060090050180030110020270010b3000⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem valid5 : Next 720720 5 rules5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def bundle : List ℕ :=
  [0x1d7d001d7e001d80001d81001d82001d84001d85001d86001d87001d89001d8c001d8d001d8f001d90001d93001d94001d97001d98001d9c001d9d001d9f001da5001da6001da7001da8001dab001dad001daf001db0001db1001db3001db7001db8001dbc001dbd001dbf001dc0001dc1001dc2001dc3001dc6001dc7001dc8001dca001dcd001dcf001dd0001dd1001dd6001dd8001dda001ddc001ddd001dde001de1001de3001de4001de5001de7001de9001deb001dec001dee001df0001df1001df2001df3001df4001df5001df8001df9001dfa001dfc001dfe001e00001e01001e03001e07001e09001e0a001e0c001e0f001e11001e13001e14001e15001e17001e18001e19001e1a001e1b001e1c001e1d001e1e001e1f001e20001e21001e22001e23001e24001e25001e27001e28001e29001e2a001e2d001e2e001e2f001e30001e34001e35001e36001e37001e3a001e3b001e3c001e3d001e3e001e40001e41001e42001e43001e44001e46001e47001e48001e49001e4a,
   0x1c54001c56001c57001c58001c59001c5a001c5b001c5d001c5e001c5f001c63001c66001c67001c6a001c6f001c70001c74001c75001c76001c7a001c7d001c7e001c84001c85001c86001c8c001c8d001c91001c96001c97001c9b001c9d001c9f001ca2001ca4001ca6001ca8001cb6001cb7001cb9001cba001cbd001cbe001cc1001cc3001cc5001cc6001cc7001cc8001cc9001ccb001ccc001cce001cd2001cd3001cd5001cd7001cdb001cdc001cdd001ce0001ce1001ce2001ce3001ce4001ce7001ce8001ceb001cf4001cf8001cf9001cff001d04001d06001d08001d0a001d0b001d0d001d0f001d10001d11001d15001d16001d17001d18001d19001d1b001d1c001d1d001d21001d22001d23001d29001d2a001d2d001d2e001d35001d36001d3c001d3e001d3f001d40001d43001d45001d47001d48001d49001d4b001d4e001d4f001d51001d53001d54001d59001d5b001d5c001d5d001d62001d63001d64001d65001d68001d69001d6a001d6c001d71001d72001d7a,
   0x1b37001b3c001b3d001b3e001b3f001b41001b43001b44001b45001b46001b47001b48001b4a001b4b001b4e001b4f001b51001b53001b54001b56001b58001b5d001b62001b63001b66001b69001b6d001b6e001b70001b71001b76001b78001b79001b7a001b7c001b80001b82001b84001b88001b89001b8a001b8b001b8d001b8f001b92001b9a001ba0001ba5001ba6001ba7001ba8001baa001bac001bad001bae001bb5001bb7001bba001bbc001bc2001bc5001bc6001bc7001bc8001bc9001bcc001bcd001bce001bcf001bd0001bd3001bd7001bd8001bdc001bdd001bde001be1001be4001be5001be7001be9001beb001bec001bee001bf0001bf2001bf3001bf4001bf5001bf9001bfb001bfe001bff001c00001c01001c05001c06001c09001c0a001c0c001c0d001c0e001c0f001c12001c19001c1d001c20001c22001c26001c2a001c2d001c2f001c30001c31001c34001c38001c3a001c3b001c3c001c42001c43001c45001c47001c49001c4c001c4f001c52001c53,
   0x1a3b001a3d001a42001a43001a44001a45001a46001a47001a48001a49001a4b001a4d001a4f001a50001a53001a54001a55001a56001a57001a59001a5a001a5b001a5f001a63001a64001a68001a69001a6a001a6d001a72001a73001a75001a77001a79001a7a001a7c001a7e001a84001a86001a88001a8a001a8c001a8d001a8f001a90001a91001a95001a96001a97001a9b001a9e001aa0001aa4001aa5001aa6001aa8001aad001aae001aaf001ab0001ab2001ab4001ab5001ab6001ab7001aba001abe001abf001ac1001ac4001ac6001ac7001ac8001ac9001aca001acc001ace001acf001ad2001ad3001ad5001ad6001ad9001ada001add001ade001ae0001ae1001ae3001ae6001ae8001aeb001aee001af1001af5001af6001af7001af8001af9001afb001afc001afd001afe001aff001b07001b08001b0c001b0e001b11001b14001b15001b16001b17001b19001b1a001b1d001b20001b21001b24001b27001b28001b29001b2c001b2d001b30001b31001b34001b35,
   0x191300191600191700191800191900191b00192300192700192800192900192a00192b00192c00193300193500193600193900193a00193c00194200194400194700194a00194b00194c00194d00194e00195400195500195600195d00195f00196100196200196500196600196a00196b00196c00197000197200197400197500197800197c00197d00197e00198400198a00198f00199100199200199500199800199900199a00199c00199d0019a00019a10019a20019a50019a60019a70019a90019ab0019ac0019af0019b10019b20019b30019b50019b60019b80019bb0019be0019c00019c10019c20019c50019c90019cb0019cc0019cd0019ce0019cf0019d00019d20019d90019da0019db0019dd0019de0019e00019e40019e70019e90019ec0019ed0019f10019f40019f60019f70019f90019fe001a00001a01001a02001a06001a07001a0c001a10001a12001a14001a15001a16001a17001a1a001a1b001a21001a24001a2a001a2e001a30001a31001a32001a35001a39,
   0x180100180200180400180500180800180900180c00180d00180f00181100181500181700181a00181b00181c00181d00181f00182200182300182400182500182600182800182c00182d00182e00183100183200183400183800183900183a00183d00184000184100184500184700184b00185100185200185300185500185600185700185800185b00185d00186200186600186700186900186a00186b00186c00186d00186f00187600187700187c00188300188500188700188800188900188c00188d00188e00189000189200189400189500189600189700189800189b00189c00189d00189e0018a40018a60018a80018a90018ac0018ad0018af0018b10018b20018b30018b60018b80018b90018bd0018bf0018c00018c20018c90018ce0018cf0018d10018d50018d70018d80018db0018dc0018dd0018de0018df0018e00018e10018e30018e40018e70018e80018ec0018ee0018f10018f50018fd00190300190400190500190700190800190900190d00190e00190f001910,
   0x16f80016f90016ff00170000170100170200170400170900170a00170b00170e00170f00171500171600171800171b00171c00171d00171e00172200172300172400172500172700172800172c00172d00172e00173000173300173700173800173c00174000174100174200174700174800174900174a00174b00174d00174e00175000175400175500175900175a00175c00175e00176100176200176400176500176700176900176a00176c00176e00176f00177100177300177400177600177700177d00177f00178000178100178400178800178a00178b00178d00178e00178f00179000179100179400179500179700179800179a00179b00179c00179e00179f0017a30017ab0017ae0017b20017b30017b60017b70017ba0017c00017c20017c30017c40017c60017c70017c80017cd0017cf0017d00017d10017d20017d30017d80017da0017db0017dc0017de0017e00017e10017e20017e30017e40017e50017e70017e80017ec0017ee0017ef0017f80017fb0017fc001800,
   0x15c80015c90015ca0015cb0015cc0015d00015d20015d40015d70015d80015d90015db0015dd0015de0015df0015e30015e90015eb0015ec0015ee0015f30015f50015f70015f80015fa0015fc0015ff00160200160400160600160900160b00160c00160e00161000161100161200161b00161d00161f00162000162100162200162300162500162900162b00162e00163000163100163200163500164000164300164400164900164a00164d00164f00165000165200165300165400165500165600165c00165d00166000166200166300166700166a00166b00166c00166e00166f00167000167700167800167c00167f00168100168200168400168500168700168900168a00168b00168c00168d00169000169100169700169900169a00169b00169d0016a30016a40016a60016a70016b00016b10016b20016b70016b90016ba0016be0016bf0016c70016cc0016cf0016d10016d20016d40016d80016d90016de0016e50016e60016e70016e80016ea0016ed0016ee0016ef0016f2,
   0x148900148a00148e00149100149200149400149a00149c00149e0014a30014ab0014ac0014ad0014ae0014af0014b10014b30014b50014bb0014bd0014be0014bf0014c00014c10014c40014cb0014cc0014cf0014d00014d20014d30014d40014d50014d90014dd0014de0014e30014e50014e90014ed0014f20014f40014f50014fa0014fc0014ff00150100150300150800150900150a00150d00151400151500151700151800151a00151b00152100152600152800152b00152e00153000153200153300153500153700153a00153c00153d00154100154200154500154800154900154c00154d00155000155100155300155600155700155800155a00155f00156100156200156600156900156d00156e00157400157600157800157a00157c00157d00158000158300158800158900158e00159100159300159400159500159700159800159c00159d0015a10015a40015a70015a80015a90015aa0015ac0015af0015b00015b10015b20015b50015b70015bd0015be0015bf0015c2,
   0x135700135900135c00135d00135e00136200136600136800136900136b00136d00137000137100137700137900137a00137d00137e00138000138200138300138400138800138900138a00138c00138e00139000139300139700139a00139b00139d00139e0013a10013a30013a40013a60013a70013a80013a90013ab0013ac0013af0013b10013b30013b40013b70013b80013bb0013be0013c10013c40013c80013cb0013cc0013cd0013ce0013d10013d40013d60013d70013da0013dc0013e10013e30013e40013e50013eb0013ee0013f00013f30013f50013f90013fa0013fc0013fe00140100140300140500140600140700140800140a00140d00140e00141600141700141800141900141b00142600142700142800142900142b00142e00143600143900143a00143b00143c00144100144200144500144600144c00145100145300145400145800145f00146100146200146400146700146b00146c00146e00147600147900147a00147b001481001482001484001485001486,
   0x124000124100124300124400124700124900124a00124e00124f00125000125100125500125700125900125a00126400126a00126e00127000127200127600127700127800127a00127b00127c00127e00127f00128900128a00128b00128c00128d00128f00129000129200129300129400129600129800129900129c00129e00129f0012a30012a50012a70012a90012aa0012ab0012ad0012af0012b30012b40012b50012b80012ba0012bb0012be0012c00012c30012c50012c60012c90012ca0012cd0012ce0012d10012d20012d30012d40012d50012d60012d80012db0012e40012e50012e80012e90012eb0012ef0012f00012f30012f50012f70012f80012fb0012fe0012ff00130300130400130800130900130a00130d00130e00131000131300131400131500131800131900131a00131c00132000132200132800132a00132c00132d00132f00133000133600133a00133c00133d00133e00134200134300134400134500134600134700134800134900134c00134f001353,
   0x112b00112c00112d00112e00113000113100113500113b00113c00113d00113e00114000114100114200114300114600114800114a00114c00114d00114f00115200115300115500115700115900115d00115e00116200116400116500116900116c00116d00117100117200117400117600117900117b00118200118700118b00118c00119000119100119300119600119f0011a00011a10011a20011a40011a60011a90011aa0011ab0011ad0011ae0011af0011b10011b20011b50011ba0011bc0011bd0011be0011bf0011c00011c10011c20011c50011c60011c70011c80011ca0011cb0011d10011d20011d30011d50011d70011d90011da0011dd0011e40011e70011ea0011eb0011ec0011ed0011ee0011ef0011f00011f50011f80011fa0011fd00120000120100120200120300120400120500120700120800120900120a00120c00121400121500121600121800121a00121b00121c00122000122100122300122600122c00123100123200123300123800123900123b00123e,
   0x107900107a00107b00107c00107d00107e00107f00108000108100108200108300108400108500108600108900108b00108c00108d00108e00109000109100109200109400109500109600109700109800109900109a00109b00109d00109e00109f0010a00010a10010a30010a40010a50010a60010a70010a80010a90010ab0010ac0010ae0010af0010b00010b10010b20010b30010b40010b50010b60010b70010b80010b90010ba0010bb0010bc0010bd0010be0010c00010c10010c40010c60010c70010ca0010cd0010ce0010d20010d30010d40010d60010d70010d80010d90010da0010db0010dc0010dd0010de0010e00010e10010e20010e40010e50010e60010e70010e90010eb0010ed0010f00010f10010f30010f40010f50010f60010f90010fa0010fb00110000110100110200110400110600110800110900110a00110b00111000111300111400111500111600111700111800111900111a00111b00111c00111d00111f00112000112300112400112500112800112a,
   0xca40002f300100100200100300100500100600100700100800100900100a00100b00100c00100e00100f00101000101100101200101300101400101500101600101700101800101900101a00101b00101d00101e00102000102100102200102300102400102500102600102700102800102900102a00102b00102d00102e00102f00103000103100103200103300103500103600103800103900103a00103b00103c00103d00103f00104000104100104200104300104400104500104600104700104800104a00104b00104c00104d00104e00104f00105000105100105200105300105500105600105700105900105a00105b00105c00105d00105e00105f00106000106100106200106300106400106600106700106900106a00106c00106d00106e00106f001070001071001072001073001074001075001076001078]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem finalCheck :
    let z := fold bundle
    Nat.Coprime (q*11) z.m ∧ q ∣ z.w ∧ Nat.Coprime (q*11) (z.w/q) ∧
      hit z.m z.w 11 3603600 := by decide +kernel

theorem deliver (a b : ℕ) (ha : 3603600 ∣ a+1) :
    Realized (11^a*q^b) := by
  let z := fold bundle
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := fold_sound _
  have hp : Nat.Prime 11 := by decide
  obtain ⟨hc,hw,cu,hd⟩ := finalCheck
  rw [mul_comm]
  refine rescue (s:=1) (Z:=z.m) (w:=z.w/q) pq hp (by decide) hz.1 hc
    (by rw [pow_one,hz.2,Nat.mul_div_cancel' hw]) cu ?_ ?_
  · rw [sum_range_one,pow_zero]; exact hp.not_dvd_one
  · rw [hz.2]
    exact ((hit_iff hp).mp hd).trans (mul_dvd_mul (geom_multiple ha) (dvd_refl _))

theorem pair_45319 (a b : ℕ) (ha : 2520 ∣ a+1)
    (unit : ¬ 11 ∣ (∑ i ∈ range (b+1),q^i)) : Realized (11^a*45319^b) := by
  change Realized (11^a*q^b)
  by_contra bad
  have gt : 11 < q := by decide
  obtain ⟨t,_,blocked,ht⟩ := Pair.obstruction (p:=11) (q:=q) (by decide) pq gt.ne bad
  have eq : t = 0 := by
    by_contra ne
    exact unit (ht (Nat.pos_of_ne_zero ne))
  rw [eq,add_zero] at blocked
  have h1 : 27720 ∣ a+1 := step blocked ha valid11
  have h2 : 55440 ∣ a+1 := step blocked h1 valid2
  have h3 : 720720 ∣ a+1 := step blocked h2 valid13
  exact bad (deliver a b (step blocked h3 valid5))

end A162657.Eleven.Wide

/-!
# The final prime of the two-prime family at 11

We use two complete intervals of shifts at high 11-adic valuation.
At lower valuations the first length can be increased by 56 whenever
increasing it by 28 would contribute a second copy of 55527473.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Final
open Finset ArithmeticFunction

structure Aux where
  m : ℕ
  w : ℕ

/-- A digit carries a 12-bit prime index and a 12-bit exponent. -/
def unpack : ℕ → ℕ → Aux
  | 0, _ => ⟨1,1⟩
  | k+1, y =>
    if y = 0 then ⟨1,1⟩ else
    let v := unpack k (y >>> 24)
    let p := FinalPrimes.atIndex (y%4096)
    let e := (y >>> 12)%4096
    if Nat.Coprime (p^e) v.m then
      ⟨p^e*v.m,((p^(e+1)-1)/(p-1))*v.w⟩
    else v

theorem sound (k y : ℕ) :
    0 < (unpack k y).m ∧ sigma 1 (unpack k y).m = (unpack k y).w := by
  have base : 0 < (1:ℕ) ∧ sigma 1 1 = 1 := ⟨one_pos,isMultiplicative_sigma.map_one⟩
  induction k generalizing y with
  | zero => exact base
  | succ k ih =>
    rw [unpack]
    dsimp only
    split_ifs with hz h
    · exact base
    · obtain ⟨hm,hw⟩ := ih (y >>> 24)
      have hp := FinalPrimes.atIndex_prime (y%4096)
      exact ⟨mul_pos (pow_pos hp.pos _) hm,by
        dsimp only
        rw [isMultiplicative_sigma.map_mul_of_coprime h,sigma_one_apply_prime_pow hp,
          Nat.geomSum_eq hp.two_le,hw]⟩
    · exact ih _


def Valid (q k g s y : ℕ) : Prop :=
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  Nat.Coprime (11*q) z.m ∧ 11^s*q ∣ W ∧ Nat.Coprime (11*q) (W/(11^s*q)) ∧
    hit z.m W q k

instance (q k g s y : ℕ) : Decidable (Valid q k g s y) := by unfold Valid; infer_instance

theorem valid_offer {q k g s y : ℕ} (hq : Nat.Prime q) (h : Valid q k g s y) :
    Offer q k g s := by
  let z := unpack 512 y
  let W := ((11^g-1)/10)*z.w
  have hz : 0 < z.m ∧ sigma 1 z.m = z.w := sound _ _
  have eq : (∑ i ∈ range g,(11:ℕ)^i)*sigma 1 z.m = W := by
    rw [hz.2,Nat.geomSum_eq (show 2 ≤ 11 by decide)]
  obtain ⟨cz,hd,cw,hp⟩ := h
  exact ⟨z.m,W/(11^s*q),hz.1,cz,eq.trans (Nat.mul_div_cancel' hd).symm,cw,
    by rw [eq]; exact (hit_iff hq).mp hp⟩

def Q : ℕ := 55527473

theorem prime : Q.Prime := by
  rw [show Q = ArcPrimes.atIndex 118 by decide +kernel]
  exact ArcPrimes.atIndex_prime _

theorem one : 11 < Q := by decide

def Low : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | k, t, y::ys => (0 < t ∧ t ≤ 56 ∧ Count Q k t ∧
      Valid Q 22 56 (56-t) y) ∧ Low (k*11) (t+1) ys

instance lowDec (k t : ℕ) (l : List ℕ) : Decidable (Low k t l) :=
  match l with
  | [] => inferInstanceAs (Decidable True)
  | y::ys =>
    letI := lowDec (k*11) (t+1) ys
    inferInstanceAs (Decidable ((0 < t ∧ t ≤ 56 ∧ Count Q k t ∧
      Valid Q 22 56 (56-t) y) ∧ Low (k*11) (t+1) ys))

theorem low_use {k t a b : ℕ} {l : List ℕ}
    (hx : 56 ∣ a+1) (hy : 22 ∣ b+2) (hu : Q ∣ a+29)
    (h : Low k t l) (hk : k ∣ b+2) (bad : ¬ Realized (11^a*Q^b)) :
    k*11^l.length ∣ b+2 := by
  induction l generalizing k t with
  | nil => simpa using hk
  | cons y ys ih =>
    rw [Low] at h
    obtain ⟨⟨ht,hm,cnt,cert⟩,rest⟩ := h
    by_cases more : k*11 ∣ b+2
    · rw [List.length_cons,pow_succ',← mul_assoc]
      exact ih rest more
    have hY := level_of_end prime cnt ht hk more
    have hd : 56 ∣ a+56+1 := by omega
    have hn : ¬Q ∣ a+56+1 := by
      rw [show a+56+1 = a+29+28 by omega,Nat.dvd_add_right hu]
      decide
    have e : Q ∣ ∑ i ∈ range 56,(11:ℕ)^i := by
      rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
      decide +kernel
    exfalso
    apply bad
    apply use_offer prime one.ne (valid_offer prime cert) hY hy
    · rwa [Nat.sub_add_cancel hm]
    · right
      rwa [Nat.sub_add_cancel hm,and_iff_right e]

def Cycle (l : List ℕ) : Prop :=
  ∀ i : Fin 56, Valid Q (22*11^8) 28 i.val (l.getD i.val 0)

instance (l : List ℕ) : Decidable (Cycle l) := by unfold Cycle; infer_instance

theorem cycle_use {a b : ℕ} {l : List ℕ} (h : Cycle l) (hk : 22*11^8 ∣ b+2) :
    Realized (11^a*Q^b) := by
  obtain ⟨t,ht⟩ := exists_level b prime
  obtain ⟨s,hs,dv,ok⟩ := Arc.two_lengths (q:=Q) (a:=a) (t:=t) (d:=28)
    (by decide) (by decide)
  have e : Q ∣ ∑ i ∈ range 28,(11:ℕ)^i := by
    rw [Nat.geomSum_eq (show 2 ≤ 11 by decide)]
    decide +kernel
  exact use_offer prime one.ne (valid_offer prime (h ⟨s,hs⟩)) ht hk dv (.inr ⟨e,ok⟩)

end A162657.Eleven.Final

/-!
# The last case at geometric period 28

The two lists complete the last pair, with larger prime 55527473.
All exponents are arbitrary natural numbers. Existence does not
require the witness to be the least possible one.

Credit: @cheniverse with GPT-6.3 Astra (Codex).
-/

namespace A162657.Eleven.Final

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def short : List ℕ :=
  [(0x1300111200110c00110b0011090011050010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000101f00101e00301d00301b00401a00301900401800301700801600401500601400901300601200901100401000100f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012e00012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e80011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118800118500117a00117100117000116f00116900116700116400115b00115400114d00114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400131f00131b00 * 2^6400),
   (0x1300111200110c00110b0011090011050010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000101f00101e00301d00301b00401a00301900401800301700801600401500601400901300601200901100401000100f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012e00012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e80011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118500117a00117100117000116f00116900116700116400115b00115400114d00114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400131f00 * 2^6400),
   (0x1300111200110c00110b0011050010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00102900102800202700402400902300102200102100202000101f00101e00301d00101c00301b00101a00301900401800301700801600401500601400901300601200901100401000100f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131f00131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012ee0012ed0012ec0012ea0012e80012e50012e30012e20012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e80011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118800118500117a00117100117000116f00116900116700116400115b00115400114d00114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400 * 2^6400),
   (0x1300111200110c00110b0011090011050010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000101f00101e00301d00301b00101a00301900401800301700801600401500601400901300601200901100401000100f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131f00131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e80011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118800118500117a00117100117000116f00116900116400115b00115400114d00114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400 * 2^6400),
   (0x1300111200110c00110b0011090011050010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000101f00101e00301d00301b00101a00301900401800301700801600401500601400901300601200901100401000100f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x132400131f00131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e80011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118500117a00117100117000116f00116900116400115b00115400114d00114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700 * 2^6400),
   (0x1300111200110c00110b0011050011020010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108500108400107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00102900102800202700402400902300102200102100202000501f00101e00301d00301b00401a00301900401800301700801600401500601400901300601200901100401000400f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012ee0012ed0012ec0012ea0012e80012e50012e30012e20012e00012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011bb0011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118500117e00117a00117100117000116f00116900116400115b00115400114d00114800114500114300114200113f00113d00113600113100113000112700111e00111b0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400131f00 * 2^6400),
   (0xc00110b0011090011050011020010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010bb0010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108900108800108700108500108400107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000501f00101e00301d00301b00101a00301900401800301700801600401500601400901300601200901100401000400f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125b00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011bb0011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118500117e00117a00117100117000116f00116900116400115b00115400114d00114800114500114300114200113f00113d00113600113100113000112700111e00111b0011140011130011120011 * 2^3200 +
      0x13b60013b50013b40013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400131f00131b00 * 2^6400),
   (0x1200110c00110b0011090011050011020010fc0010fa0020f70010f60010f50010f40010ef0010ea0010e60010e50010e40010e30010de0010d90010d80010d70010d40010d30010c90010c70010c30010c10010b90010b60010b50010b20010b00010ad0010a80010a70010a50010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108500108400107d00107600107400107200106f00106b00106a00106800106500106300106100105f00105d00105b00105800105600105500105200105000104e00104b00104a00104800104700104600104500104200104000103e00103c00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00402900102800202700402400902300102200102100202000501f00101e00301d00301b00101a00301900401800301700801600401500601400901300601200901100401000400f00400e00a00d00a00c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x131b00131800131700131300130f0013090013040013000012fe0012fd0012f80012f60012f10012ee0012ed0012ec0012ea0012e80012e50012e30012e20012da0012d90012d80012d70012d40012d20012cf0012cd0012c60012bc0012bb0012ba0012b80012b70012b50012b40012b30012ae0012ad0012ab0012a80012a300129d00129900128e00128b00128400127a00127100127000126f00126d00126b00126900126500126100125d00125c00125900124e00124d00124b00124900124200123800123600123400123300123000122d00122900122100121100120b0012080012050012030011ff0011fb0011f90011f80011f70011f60011f10011f00011ea0011e70011e50011e40011de0011dd0011d90011cf0011c90011c70011c60011bb0011ba0011b70011b30011ad0011a30011a200119d00119b00119600118b00118500117e00117a00117100117000116f00116900116400115b00115400114d00114800114500114300114200113f00113d00113600113100113000112700111e00111b0011140011130011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a50013a40013a30013a100139c00139b00139a00139900139700139600139500139100138f00138800138400138300137d00137800137600137000136f00136c00136a00136900136500135e00135a00135900135700135600135400135200134f00134e00134d00134400134300134200133e00133b00133900133700133600133400133100132b00132700132400131f00 * 2^6400)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem short_ok : Low 22 1 short := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private def long : List ℕ :=
  [31159534866100323883932138065485441067381675264387261237563547,
   0x138f00136500136400135000134c00133f00133200130d0012e60012e40012b50012b20012960012900012720011d90011b500109b00100d,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010d40010c20010b60010b200109b00107700107400105000104a00104300103d00103b00103a,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010dd0010d40010c20010b60010b200109b00107700107400105000104a00104300103d00103b00103a,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00107700107400105000104a00104300103d00103b00103a,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00107700107400105000104a00104300103d00103b00103a001037,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011450011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00107700107400105000104a00104300103d00103b00103a001037,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011450011140010fb0010f10010dd0010d40010c20010b60010b200109b00109500107700107400105000104a00104300103d00103b00103a001037,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012060011f40011e10011d90011b50011b400119c0011540011450011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00109500107700107400105000104a00104300103d00103b00103a001037,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012080012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00109500107700107400105700105000104a00104300103d00103b00103a001037,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012080012060011f40011e10011d90011b50011b400119c0011540011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00109500107700107400105700105000104a00104300103d00103b00103a00103700100d,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012650012500012390012230012190012080012060011f40011e10011d90011b50011b400119c0011540011450011140010fb0010f10010e50010dd0010d40010c20010b60010b200109b00109500107700107400105700105000104a00104300103d00103b00103a00103700100d,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012700012650012500012390012230012190012080012060011f40011e10011d90011be0011b50011b400119c00116f0011540011230011140010fb0010f30010f10010e50010d40010c20010b60010b200109f00109b00107700107400106000105000104a00103d00103b00103a00103700103300102e00102b00102900102600102300102100101e00101b00101800101700101200101100100f00100e00100b00400a00200900400800900700900500800300900201600101d000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129900129600129000128b00127d00127200127000126900126500125900125000123900122300121f0012190012080012060011f40011ec0011e10011d90011be0011b50011b400119c00116f0011540011230011140010fb0010f30010f10010ef0010e50010e20010dd0010d40010c20010b60010b200109b00107700107400106000105b00105700105000104a00104300103d00103b00103a00103300102e00102b00102900102600102300102100101e00101b00101800101700601200101100100f00100e00200b00400a002009004008003006009005009003009002016001027000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129600129000127d00127200127000126500125000123900122300121f0012190012080012060011f40011ec0011e10011d90011b50011b400119c00116f0011540011450011230011140010fb0010f30010f10010e50010e20010d40010c20010b200109f00109b00109500107700107400106000105000104a00103d00103b00103a00103700103300102e00102b00102900102600102300102100101e00101b00101800101700101200101100100f00100e00400b00300a004009004008009007009005008003009002016001027000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129e00129d00129600129000127d00127200127000126500125000123900122300121f0012190012080012060011f40011ec0011e10011d90011be0011b50011b40011b300119c00117200116f0011540011450011230011140010fb0010f40010f30010f10010e60010e50010e20010d40010c20010b200109b00109200107700107400106500106000105000104a00103d00103b00103a00103700103300102e00102b00102900102600102300202100101e00101b00101900101800101700101200101100100f00400e00100b00400a004009004008009007009006009005009003009002016001027000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129400129000128b00127d0012720012700012690012650012590012500012390012230012190012080012060011f40011e10011d90011b50011b400119c00116f0011540011340011140010fb0010f30010f10010ef0010e80010e50010dd0010d40010c20010b60010b200109f00109b00107700107400106000105b00105000104a00103d00103b00103a00103700103300102e00102b00102900102600102500102300102100101f00101e00101b00101800101700101400601200101100100f00100e00100d00400c00400b00200900400800900700900500800300900200e001023000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a70012a200129d00129900129600129000128100127d00127200127000126500125000123900122300121f0012190012080012060011f40011ec0011e10011d90011b50011b400119c00116f0011540011450011140010fb0010f10010e50010e20010dd0010d40010c20010b60010b200109f00109b00109500107700107400106c00106000105700105000104a00103e00103d00103b00103a00103700103300102e00102b00102900102600102300102100101e00101b00101800101700101200101100100f00100e00100d00400b00300a00400900400800900700200600800300900200c001027000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129400129000128b00127d0012720012700012690012650012590012500012440012390012230012190012080012060011f40011e10011d90011c70011be0011b50011b400119c00116f00115e0011540011450011340011140010fb0010f30010f10010ef0010e80010e50010d40010c20010b60010b200109f00109b00109500107700107400105b00105700105000104a00103d00103b00103a00103400103300102e00102b00102900102600102500102300102100101e00101b00101800101700601200101100100f00100e00400c00400b00400a00200900400800900700900500800300600200e001022000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129e00129d00129900129600129000127d0012720012700012650012500012390012230012190012080012060011f40011e10011d90011be0011b50011b400119c00117200116f0011540011450011370011230011140010fb0010f30010f10010e50010dd0010db0010d40010c20010b60010b20010a300109b00109500109200107700107400105700105200105000104a00104300103d00103b00103a00103700103400103300103200102e00102b00102900102600102300202100101e00101b00101800101700101200101100100f00100e00100d00100b00400a00400900400800900700300600900500600300700201600101c000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012700012650012580012500012390012230012190012080012060012040011f40011e10011d90011be0011b50011b400119c00116f0011540011450011230011140010fb0010f30010f10010e50010dd0010d40010c20010b60010b200109b00109500107700107400105700105000104a00103e00103d00103b00103a00103700103400103300102e00102b00102900102600102300102100101e00101b00101800101700101600101200101100100f00100e00100d00400a002009004008002006009005009003008002016001025000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012700012650012580012500012390012230012190012080012060012040011f40011e10011d90011be0011b50011b400119c00116f0011540011450011230011140011030010fb0010f30010f10010e50010dd0010d40010c20010b60010b200109b00109500109200107700107400105900105700105000104a00103e00103d00103b00103a00103700103400103300102e00102b00102900102600102300102100101e00101b00101800101700101600101200101100100f00100e00100d00100b00400a004008009007002006009005009003008002016001025000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133800133400133200132d00132000130d0012f60012eb0012e60012e40012e30012c10012b70012b50012b20012a80012a700129d00129900129600129000127d00127200127000126500125a0012500012390012230012190012080012060011f40011e10011d90011c70011be0011b50011b40011b300119c00116f0011540011450011230011140011030010fb0010f40010f30010f10010e60010e50010dd0010d40010c20010b60010b200109b00109500109200107700107400106500105900105700105000104a00103e00103d00103b00103a00103700103400103300102e00102c00102b00102900102600102300102100101e00101b00101800101700101200101100100f00400e00100d00100b00400a004008009007002006009005009003006002016001016000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129000127d0012720012700012650012500012390012230012220012190012080012060011f40011e10011d90011be0011b50011b400119c00116f0011540011450011140010fb0010f30010f10010e60010e50010dd0010d40010c20010b60010b20010aa00109b00109500109200107700107400106500105700105000104a00103d00103b00103a00103700103400103300102e00102c00102b00102900102600102300102100101e00101b00101a00101900101800101700101600101300101200101100100f00100e00100d00100b00400a00200900400800900700900600900500900300800201300101f000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129400129000128b00127d0012720012700012690012650012590012500012390012230012190012080012060011f40011e10011d90011be0011b50011b400119c00116f0011540011450011340011310011140010fb0010f30010f10010ef0010e80010e60010e50010dd0010db0010d40010c20010b60010b20010a300109f00109b00109500107700107400106500105b00105700105000104a00104300103e00103d00103b00103a00103700103400103300103200102e00102b00102900102600102500102300102100101f00101e00101b00101a00101800301700601200101100100f00100e00100d00400c00400b00400a00200900400800900700200600900500800300b00200e00101c000,
   0x13b60013b50013b400138f00136500136400135500135000134c00133f00133400133200132d00132000130d0012f60012eb0012e60012e40012e30012b70012b50012b20012a80012a700129d00129900129600129400129000128b00127d0012720012700012690012650012590012500012390012230012190012080012060011f40011e10011d90011be0011b50011b400119c00116f0011540011450011340011310011140010fb0010f30010f10010ef0010e80010e60010e50010dd0010d40010c20010b60010b200109f00109b00109500109200107700107400106500106000105b00105700105000104a00103e00103d00103b00103a00103700103400103300103200102e00102b00102900102600102500102300102100101f00101e00101b00101800301700601200101100100f00100e00100d00400c00400b00400a00200900400800900700200600900500800300900200e00101d000,
   0x13b60013b50013b400138f00138600138400136500136400135500135000134c00133f00133500133400133200132d00132000131900130d0012ff0012f70012f60012eb0012e60012e50012e40012e30012ce0012b70012b50012b40012b20012ae0012a80012a700129d00129900129600129000127d00127200126500125000123e0012390012280012230012220012190012130012080012060011f40011e10011d90011b50011b40011ae0011a000119c00115400114500113e00113100112f00112100111400110f0010fb0010f80010f10010ee0010e50010dd0010d40010c80010c20010b60010b20010b100109b00109500107700107500107400106600105700105300105000104a00104300104100103d00103b00103a00103700103400103300103200103100302e00102c00102b00102900102600102300102200102100101f00101e00201a00201800301700101500201300101100101000200f00200e00100d00400b00300a00200900500800600700600601200501800302200201e00105f000,
   0x13b60013b50013b400138f00138600136500136400135500135000134c00133f00133500133400133200132d00132000131b00130d0013030012f70012f60012eb0012e60012e40012e30012d50012ce0012b70012b50012b20012b00012a80012a70012a300129d00129900129600129000127d00127200127000126b00126500125000123e0012390012230012220012190012130012080012060011f40011e10011d90011c00011b50011b400119c00116f00116e0011540011450011300011210011140010fb0010f70010f10010ee0010e50010dd0010d40010cc0010c80010c20010b60010b200109b00109500109200107700107400105700105300105000104a00104400103d00103b00103a00103700103400103300102e00102b00102900102600102300102200102100101f00101e00201a00401800101600101300201200201100101000200f00200e00100d00600b00300a00600900400800900700300600600501800301d00201e00105f000,
   0x13b60013b50013b400138f00138600136500136400135500135000134c00133f00133500133400133200132d00132000131b00130d0012f70012f60012eb0012e60012e40012e30012d60012d50012ce0012cb0012b70012b50012b20012b00012a80012a70012a50012a300129d00129900129600129400129000127d00127200126b00126500125000123e0012390012310012280012230012220012190012130012080012060011f40011e30011e10011d90011be0011b50011b40011b00011a000119c00119a0011750011560011540011450011300011140010fb0010f70010f10010ee0010e50010dd0010d80010d40010c80010c20010b60010b200109b00109500107700107500107400105700105300105000104e00104a00103e00103d00103b00103a00103700103400103300102e00102b00102900202600102300102200102100101f00101e00101d00101a00401800201700201100200f00100d00400c00100b00400a00600900600800600700500600600501800301200201e00105f000,
   0x13b60013b50013b400138f00138400136500136400135c00135500135000134c00133f00133400133200132d00132000130d00130b0013030012f60012ef0012eb0012e60012e50012e40012e30012b70012b50012b40012b20012ae0012a80012a700129d00129900129600129400129000128b00127d00127700127200126900126500125900125000123f0012390012380012280012240012230012190012080012060012050011f40011e10011d90011d60011c00011be0011b50011b40011a000119c00119b00117800115400114500113f0011340011200011140010fb0010f10010ef0010e80010e50010e30010dd0010d40010c20010b60010b200109b00109500107700107600107500107400106000105700105000104a00104400104300103d00103b00103a00103900103700103400103300302e00102c00102b00102900102600102500102300202100101f00101e00101d00101b00101a00101800101700101600101400401300601200201100201000100f00200e00400c00600b00400a00500900500800600700900601200500c00300900203b0010b3000,
   (0x5000134c00133f00133700133400133200132d00132000131900130d0012f60012ef0012eb0012e60012e50012e40012e30012e20012b70012b50012b40012b20012ae0012a80012a700129d00129900129600129000127d0012720012650012500012390012360012240012230012190012080012060011f40011e50011e10011d90011d60011b50011b40011b300119c00118c00118400115400114800114500113800113400113100112100112000111400110f0011020010fb0010f40010f10010e80010e50010dd0010d40010ce0010c20010c10010be0010b90010b60010b20010ae00109b00109500107700107400106e00106d00106b00106600106300105d00105700105000104a00104900104500104300104100103d00103b00103a00103700103300103200102e00102b00102900102600102300202100202000101f00101e00101b00201a00201800301700101600201500201400201200101100201000400f00400e00100d00100c00400b00600a00100900500800500700900601200502b00302200204a001059000 * 2^0 +
      0x13b60013b50013b400138f00138400137c00137900136a0013650013640013620013550013 * 2^3200),
   (0x3200132d00132000131900130d0012f60012ef0012eb0012e60012e50012e40012e30012e20012b70012b50012b40012b20012ae0012a80012a700129d00129900129600129000127f00127d0012720012650012500012390012360012240012230012190012080012060011f40011e50011e10011d90011d60011b50011b40011b300119c00118c00118400115400114800114500113f00113800113400113100112100112000111400110f0011020010fb0010f40010f10010e80010e50010dd0010d40010ce0010c20010c10010be0010b90010b60010b20010ae00109b00109500108d00107700107400106e00106d00106b00106600106300105d00105700105300105000104a00104900104500104300104100103d00103b00103a00103700103300103200102e00102b00102900102600102500302300202100202000101f00101e00101b00201a00201800301700101600201500201400201200101100201000400f00400e00300d00100c00400b00600a00100900500800500700900601200502b00302200204a001059000 * 2^0 +
      0x13b60013b50013b400138f00138400137c00137900136a00136500136400136200135500135000134c00133f0013370013340013 * 2^3200),
   (0x4500133f00133700133400133300133200132d00132000131b00130d0013030012f60012eb0012e60012e50012e40012e30012e20012de0012c70012b70012b50012b40012b20012ae0012a80012a70012a300129f00129d00129900129800129600129000128b00127d00127200127000126b0012690012650012590012500012390012350012230012190012080012060011f40011e50011e10011db0011d90011d50011c00011b50011b400119c00118600116f00116700115400114c00114500113f0011300011140010fb0010f10010ef0010e50010dd0010d40010cc0010c50010c20010be0010b60010b200109b00109500107700107400105b00105700105000104a00104800104400104300103e00103d00203b00103a00103900103800103700103600103400103300102f00202e00102b00102900102600102300102100301e00101c00101b00101a00401800101700201600101400101300601200201100301000100f00300d00300c00600b00600a00600900900800200700500601200501500301600203c00108f000 * 2^0 +
      0x13b60013b50013b40013a800138f00138400137700137400136500136400135500135000134c0013 * 2^3200),
   (0x3400133200132d00132000131b00130d0012f60012ef0012eb0012e60012e50012e40012e30012dc0012b70012b50012b40012b20012ae0012a80012a70012a300129d00129900129600129000127f00127d0012720012700012650012500012390012240012230012190012080012060011f40011e50011e10011d90011d60011d00011b50011b40011b300119c00118c00118400116f00115400114800114500113800113400113100112100112000111400110f0011030011020010fd0010fb0010f40010f10010e80010e60010e50010dd0010d40010c20010be0010b60010b20010ae00109b00109500107700107400106e00106b00106500106000105900105700105000104a00104900104300104100103e00103d00103b00103a00103700103300103200102e00102b00102900102600102500102300202100101f00101e00101b00201a00201800301700101600101500101400101300201200101100201000400f00400e00100d00300c00400b00600a00600900400800900700500601200501d00300900204a0010b3000 * 2^0 +
      0x13b60013b50013b400138f00138400137c00137900136500136400136200135500135000134c00133f0013370013 * 2^3200),
   (0xb40012b20012b10012ae0012a80012a70012a300129f00129d00129900129600129400129000127d0012720012700012660012650012500012390012320012230012190012080012060012000011fe0011fd0011f40011e50011e30011e10011d90011cb0011c40011b50011b40011b20011b000119c00117500116f00115400114800114500113f00112100112000111400110f00110c0011030011020011010010fb0010fa0010f70010f10010e50010dd0010da0010d80010d40010d10010ce0010c20010b60010b50010b200109b00109500108d00108100107800107700107500107400107200105d00105900105700105300105200105000104a00104800104300104200104100104000103e00103d00203b00103a00103700103600103400203300102e00102c00102b00102900102700202600102400302300202100202000101f00101e00101c00101b00201a00201800201700201600201400201200101100201000400f00300d00400c00300b00600a00600900900800d00700b00601200501800301f00204f00108f000 * 2^0 +
      0x13b60013b50013b400138f00138400137700136e00136500136400135500135000134c00133f00133700133400133200132d00132000131b00130d0013070013010012f60012f40012eb0012e60012e50012e40012e30012e10012db0012b70012b50012 * 2^3200),
   (0xe60012e50012e40012e30012e20012df0012b70012b50012b40012b20012ae0012a80012a70012a60012a30012a000129f00129d00129900129600129000128500127e00127d0012720012710012700012650012500012390012230012190012080012060011fe0011f40011e50011e10011d90011c40011bf0011b50011b40011b300119c00116f00116700115400114800114500113400113200113100112100112000111a0011170011140011020011010010fb0010f40010f10010e80010e60010e50010dd0010d40010ce0010c60010c20010c10010be0010b90010b60010b200109b00109500108400107700107400106800106500106000105700105200105000104d00104a00104500104300103e00103d00103b00103a00103700103500103400103300103200102e00102b00102900102700102600102500102300202100101f00101e00101c00201a00101800301700101600201400201200201100201000400f00400e00100d00300c00400b00600a00600900400800900700500601200502b00301800205900108f000 * 2^0 +
      0x13b60013b50013b400138f00138400137700136a00136500136400135500135000134c00133f00133700133400133200132d00132000131b00130d0012f60012eb0012 * 2^3200),
   (0xeb0012e60012e50012e40012e30012e10012db0012b70012b50012b40012b20012ae0012a80012a700129d00129900129600129400129000128b00127d0012720012700012690012650012590012540012500012390012380012240012230012190012130012080012060012050011fd0011f40011e50011e10011d90011d60011b50011b40011b30011b200119c00119b00116f00115400114800114500112100112000111400110f0011030011020010fb0010f70010f40010f10010ef0010ee0010e60010e50010e30010dd0010d40010cc0010c20010be0010b60010b20010a900109b00109500108700108100107700107400106e00106b00106500105d00105900105700105000104a00104700104500104300104100103d00103b00103a00103700103300102e00102c00102b00102900102600102300102200202100101f00101e00101b00201a00201800101700101600101500401300601200201100201000400f00400e00100d00400c00300b00600a00500900400800900700900601200501800302c00204f001059000 * 2^0 +
      0x13b60013b50013b400138f00138600138400136e00136500136400135500135000134c00133f00133700133500133400133200132d00132800132000130d0013070012f60012f40012ef0012 * 2^3200),
   (0x6b00126500126200125f00125100125000123e00123a0012390012380012230012190012180012080012060012050011f40011e30011e10011dc0011d90011d00011cc0011be0011b50011b40011b000119c00119b00119500118700118300116f00116e00116800116100115b00115400114b00114500113000112e00112800112400112200111800111400111100110c00110a0010fd0010fc0010fb0010f30010f10010e80010e50010e30010dd0010d40010cc0010ca0010c50010c20010b60010b20010af00109c00109b00109500108e00108d00108800107b00107700107600107400106b00105f00105700105300105000104e00104a00104700104300104200103d00103b00103a00303800203700103600103400203300103200102f00302e00102c00102b00102900202600102500102400302300202200102100101f00301e00101c00401a00101900401800301700201600101500101400401300201100101000200f00a00d00900c00400b00400a00100900900800700700900600900501d00303b00203d001149000 * 2^0 +
      0x13b60013b50013b40013aa0013a200139400138f00138e00138200137b00136500136400136100135500135000134d00134c00134800133f00133400133200132f00132d00132000131c00131500130e00130d0012fd0012f60012eb0012e60012e40012e30012e00012dc0012d90012d30012ce0012b90012b70012b50012b20012aa0012a80012a700129d00129900129700129600129400129000127d0012720012700012 * 2^3200),
   (0x3e00123a0012390012380012230012190012180012080012060012050011f40011e30011e10011e00011dc0011d90011d00011cc0011be0011b50011b40011b00011ab00119c00119b00119500118700118300116f00116e00116800116100115b00115400114b00114500113000112e00112800112400112200111800111400111100110c00110a0010fd0010fc0010fb0010f30010f10010e80010e50010e30010e00010dd0010d40010cc0010ca0010c50010c20010b60010b20010af00109c00109b00109500108e00108d00108800107b00107700107600107400106b00105f00105700105300105000104e00104a00104700104300104200103d00103b00103a00303800203700103600103400203300103200102f00302e00102c00102b00102900202600102500102400302300202200102100101f00301e00101d00101c00101b00401a00101900401800301700201600101500101400401300401200201100101000200f00a00d00900c00400b00400a00100900900800700700900600900501d00303b00203d001149000 * 2^0 +
      0x13b60013b50013b40013aa0013a200139400138f00138e00138200137b00136500136400136100135500135000134d00134c00134800133f00133400133200132f00132d00132000131c00131500130e00130d0012fd0012f60012eb0012e60012e40012e30012e00012dc0012d90012d30012ce0012b90012b70012b50012b20012aa0012a80012a700129d00129900129700129600129400129000127d00127200127000126b00126500126200125f0012510012500012 * 2^3200),
   (0x9d00129900129700129600129400129000128000127f00127d00127200127000126500125e0012500012460012390012270012230012190012080012060011f40011ef0011e50011e10011e00011d90011d40011cc0011ca0011b50011b40011b30011b10011ab00119c00119500118400117c00116f00116b00115400114800114500113d00112700112500112100112000111400110f00110c0011020010fb0010f70010f40010f10010e60010e50010e30010e00010dd0010d40010c50010c20010be0010b60010b20010aa0010a600109b00109800109500109200108d00108600107700107600107400106500106000105d00105700105000104a00104900104800104600104500104300104100103d00103b00103a00103800103700103400203300103200102f00102e00102c00102b00102900102600302300202100101f00301e00101c00101b00201a00301900201800301700101600401300401200101100201000400f00400e00400c00400b00600a006009009008009007009006006005012003013002063001107000 * 2^0 +
      0x13b60013b50013b400138f00138100136b00136800136500136400135500135000134c00134a00134100133f00133700133400133200132d00132000131b00130d0012fb0012f60012eb0012e60012e40012e30012dd0012d50012b70012b50012b20012b00012a80012a70012a30012 * 2^3200),
   (0x9900129700129600129400129000128000127f00127d00127200127000126500125e0012500012460012390012270012230012190012080012060011f40011ef0011e50011e10011e00011d90011d40011cc0011ca0011b50011b40011b30011b10011ab00119c00119500118400117c00116f00116b00115400114800114500113d00112700112500112100112000111400110f00110c0011020010fb0010f70010f40010f10010e60010e50010e30010e00010dd0010d40010c50010c20010be0010b60010b20010aa0010a600109b00109800109500109200108d00108600107700107600107400106500106000105d00105700105300105000104a00104900104800104600104500104300104100103d00103b00103a00103800103700103400203300103200102f00102e00102c00102b00102900102600302300202100101f00301e00101c00101b00201a00301900201800301700101600401300401200101100201000400f00400e00400c00400b00600a006009009008009007009006006005012003013002063001107000 * 2^0 +
      0x13b60013b50013b400138f00138100136b00136800136500136400135500135000134c00134a00134100133f00133700133400133200132d00132000131b00130d0012fb0012f60012eb0012e60012e40012e30012dd0012d50012b70012b50012b20012b00012a80012a70012a300129d0012 * 2^3200),
   (0x9900129700129600129400129000128000127f00127d00127200127000126500125e0012500012460012390012270012230012190012080012060011f40011ef0011e50011e10011e00011d90011d40011cc0011ca0011b50011b40011b30011b10011ab00119c00119500118400117c00116f00116b00115400114800114500113d00112700112500112100112000111400110f00110c0011020010fb0010f70010f40010f10010e60010e50010e30010e00010dd0010d40010c50010c20010be0010b60010b20010aa0010a600109b00109800109500109200108d00108600107700107600107400106500106000105d00105700105300105000104a00104900104800104600104300104100103d00103b00103a00103800103700103400203300103200102f00102e00102c00102b00102900102600302300202100101f00301e00101c00101b00201a00301900201800301700101600401300401200101100201000400f00400e00300d00400c00400b00600a006009009008009007009006006005012003013002063001107000 * 2^0 +
      0x13b60013b50013b400138f00138100136b00136800136500136400135500135000134c00134a00134100133f00133700133400133200132d00132000131b00130d0012fb0012f60012eb0012e60012e40012e30012dd0012d50012b70012b50012b20012b00012a80012a70012a300129d0012 * 2^3200),
   (0x9400129000128000127f00127d00127200127000126500125e0012500012460012390012270012230012190012130012080012060011f40011e50011e10011e00011d90011d40011cc0011ca0011b50011b40011b30011b10011ab00119c00119500118400117c00116f00116b00115400114800114500113d00112700112500112100112000111400110f00110c0011020010fb0010f70010f40010f10010ee0010e60010e50010e30010e00010dd0010d40010c50010c20010be0010b60010b20010aa0010a600109b00109500109200108d00108600107700107600107400106500106000105d00105700105300105000104a00104900104800104600104500104300104100103e00103d00103b00103a00103800103700103400203300103200102f00102e00102c00102b00102900102600302300202200202100101f00301e00101c00101b00201a00301900201800301700101600401300401200101100201000400f00400e00300d00400c00400b00600a006009009008009007005006006005018003013002063001107000 * 2^0 +
      0x13b60013b50013b400138f00138600136b00136800136500136400135500135000134c00134a00134100133f00133700133500133400133200132d00132000131b00130d0012fb0012f60012eb0012e60012e40012e30012dd0012d50012b70012b50012b20012b00012a80012a70012a300129d0012990012970012960012 * 2^3200),
   (0x80012060012050011f40011e50011e30011e10011e00011dc0011d90011d40011cc0011b50011b40011b30011b00011ab00119c00119b00119500118400116f00116e00116800116700115400114b00114800114500113f00113d00113000112700112400112200112000111800111400111100110c00110a0011050011020010fc0010fb0010f70010f40010f10010e80010e60010e50010e00010dd0010d40010cc0010c50010c20010c10010be0010bb0010b90010b60010b20010aa0010a400109c00109b00109500108e00108d00108800107b00107700107600107400106b00106a00106500106000105f00105700105300105000104a00104800104500104300103d00103b00103a00303800103700203300103200102f00102e00102c00102b00102900202600102500102400302300202200102100101f00301e00101c00101b00401a00301900401800301700201600101500101400401200201100201000400f00400e00300d00400c00400b00600a00600900e00800900700900601200502b00303b002063001149000 * 2^0 +
      0x13b60013b50013b40013aa0013a200139400138f00138e00138400138200137b00136a00136900136800136500136400135500135000134c00133f00133700133400133200132f00132d00132000131c00131b00131500130e00130d0012fb0012f60012eb0012e60012e50012e40012e30012e20012d30012b70012b50012b40012b20012ae0012aa0012a80012a70012a300129d00129900129700129600129400129000128000127f00127d00127200127100127000126b00126500126200125f00125e00125000123a0012390012380012360012270012230012190012180012 * 2^3200),
   (0x80012060012050011f40011e50011e30011e10011e00011dc0011d90011d40011cc0011b50011b40011b30011b00011ab00119c00119b00119500118400116f00116e00116800116700115400114b00114800114500113f00113d00113000112700112400112200112000111800111400111100110c00110a0011050011020010fc0010fb0010f70010f40010f10010e80010e60010e50010e00010dd0010d40010cc0010c50010c20010c10010be0010bb0010b90010b60010b20010aa0010a400109c00109b00109500108e00108d00108800107b00107700107600107400106b00106a00106500106000105f00105700105300105000104a00104800104500104300103d00103b00103a00303800103700203300103200102f00102e00102c00102b00102900202600102500102400302300202200102100101f00301e00101c00101b00401a00301900401800301700201600101500101400401200201100201000400f00400e00300d00400c00400b00600a00600900e00800900700900601200502b00303b002063001149000 * 2^0 +
      0x13b60013b50013b40013aa0013a200139400138f00138e00138400138200137b00136a00136900136800136500136400135500135000134c00133f00133700133400133200132f00132d00132000131c00131b00131500130e00130d0012fb0012f60012eb0012e60012e50012e40012e30012e20012e00012d30012b70012b50012b40012b20012ae0012aa0012a80012a70012a300129d00129900129700129600129400129000128000127f00127d00127200127100127000126b00126500126200125f00125e00125000123a0012390012380012360012270012230012190012180012 * 2^3200),
   (0x60012050011f40011e50011e30011e10011e00011dc0011d90011d40011cc0011b50011b40011b30011b00011ab00119c00119b00119500118400116f00116e00116800116700115400114b00114800114500113f00113d00113000112700112400112200112000111800111400111100110c00110a0011050011020010fc0010fb0010f70010f40010f10010e80010e60010e50010e00010dd0010d40010cc0010c50010c20010c10010be0010bb0010b90010b60010b20010aa0010a400109c00109b00109500108e00108d00108800107b00107700107600107400106b00106a00106500106000105f00105700105300105000104a00104900104800104500104300103d00103b00103a00303800103700203300103200102f00102e00102c00102b00102900202600102500102400302300202200102100101f00301e00101c00101b00401a00301900401800301700201600101500101400401200201100201000400f00400e00300d00400c00400b00600a00600900e00800900700900601200502b00303b002063001149000 * 2^0 +
      0x13b60013b50013b40013aa0013a200139400138f00138e00138400138200137b00136a00136900136800136500136400135500135000134c00133f00133700133400133200132f00132d00132000131c00131b00131500130e00130d0012fb0012f60012eb0012e60012e50012e40012e30012e20012e00012d30012b70012b50012b40012b20012ae0012aa0012a80012a70012a300129d00129900129700129600129400129000128000127f00127d00127200127100127000126b00126500126200125f00125e00125000123a0012390012380012360012270012230012190012180012080012 * 2^3200),
   (0x1300111200110c00110b0011090011050011020010fc0010fb0010f80010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010b90010b60010b20010b10010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103e00103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00101900401800301700401600401500601400201300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x130c0013090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114300114200113f00113e00113100113000112e0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00 * 2^6400),
   (0x1400111300111200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103e00103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00101900401800301700401600401500601400101300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x130f00130d00130c0013090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114300114200113f00113100113000112e0011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300 * 2^6400),
   (0x1400111300111200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010e30010dd0010d90010d80010d70010d40010d30010c90010c70010c30010c20010c10010b90010b60010b20010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00301900401800301700401600401500601400401300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x130d00130c0013090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114300114200113f00113d00113100113000112e0011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00 * 2^6400),
   (0x1400111300111200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00101900401800301700401600401500601400101300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x130d00130c0013090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113100113000112e0011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00 * 2^6400),
   (0x1400111300111200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010be0010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00101900401800301700401600401500601400101300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x130d00130c0013090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113100113000112e0011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00 * 2^6400),
   (0x1300111200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010e30010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010be0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103e00103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00301900401800301700401600401500601400401300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x13090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113d00113100113000112e0011140011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00130c00 * 2^6400),
   (0x1200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010e30010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010be0010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00102c00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00101a00301900401800301700401600401500601400401300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x13040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113d00113100113000112e0011140011130011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00130c00130900 * 2^6400),
   (0x1200110c00110b0011090011050011020010fc0010fb0010f70010f60010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010be0010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00202d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00401a00101900401800301700401600401500601400101300601200a01100401000400f00100e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x13090013040013000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012e00012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b00011ad0011a90011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114300114200113f00113100113000112e0011140011130011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00130c00 * 2^6400),
   (0xb0011090011050011020010fc0010fb0010f70010f60010f40010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c70010c30010c20010c10010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106500106300105f00205d00105b00105700105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00102c00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00401a00101900401800301700401600401500601400101300601200a01100401000400f00400e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x13000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b30011b00011ad0011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113100113000112e00111400111300111200110c0011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00130c00130900130400 * 2^6400),
   (0xc00110b0011090011050011020010fc0010fb0010f70010f60010f40010f20010f10010ef0010ea0010e60010e50010e40010dd0010d90010d80010d70010d40010d30010c90010c30010c20010c10010be0010bb0010b90010b60010b20010a40010a200109d00109b00109a00109900109600109500109200109100108c00108b00108a00108900108800108700108600108500108400107d00107b00107700107600107400107200106f00106b00106a00106700106500106300105f00205d00105b00105600105500105200105000104e00104a00104900104800104600104500104300104200104000103d00103b00103a00103800103700103600103500203300303200103100203000102f00302e00102d00302b00402900102800202700202600202400902300202200202100202000501f00101e00101d00501c00401b00401a00101900401800301700401600401500601400101300601200a01100401000400f00400e00a00d00900c00900b00d00a00d00900e00801300701800601200502b0030610020bc001245000 * 2^0 +
      0x13000012fd0012f80012f60012f10012ee0012ed0012eb0012ea0012e80012e60012e50012e40012e30012e20012e00012da0012d90012d70012d40012d20012cf0012c60012bc0012ba0012b70012b50012b40012b30012b20012ae0012ab0012a80012a70012a300129d00129b00129a00129900129600129400129000128b00128400127d00127a00127200127100127000126d00126b00126900126500126100125d00125c00125b00125900125000124d00124200123900123800123600123300123000122900122300121900121100120b0012080012060012050012030011ff0011fb0011f90011f80011f70011f60011f40011f00011ea0011e70011e50011e40011e30011e10011de0011dd0011d90011c90011c70011bb0011ba0011b50011b40011b30011b00011ad0011a30011a200119d00119c00119b00119600119200118b00118a00118800118500117e00117c00117a00117100117000116f00116700115b00115400114d00114800114500114300114200113f00113100113000112e0011140011130011120011 * 2^3200 +
      0x13b60013b50013b40013b00013af0013ac0013ab0013a90013a30013a100139c00139b00139900139500139100138f00138400138000137d00137800137000136c00136a00136900136500136400135e00135a00135900135700135600135500135200135000134e00134d00134c00134400134300134200133f00133b00133900133700133600133400133200133100132d00132700132400132000131f00131b00131700131300130f00130d00130c00130900130400 * 2^6400)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem long_ok : Cycle long := by decide +kernel

theorem pair_55527473 (a b : ℕ) (ha : 27720 ∣ a+1) (hb : 2 ∣ b+2) : Realized (11^a*55527473^b) := by
  by_contra bad
  obtain ⟨hx,hy,last⟩ := Arc.narrow28 ha hb bad
  have hk : 22*11^8 ∣ b+2 := by
    rcases last with hu|hd
    · have h := low_use (a:=a) (by omega) hy hu short_ok hy bad
      rwa [show short.length = 8 by decide +kernel] at h
    exact (show 22*11^8 ∣ 22*11^16 by decide +kernel).trans hd
  exact bad (cycle_use long_ok hk)

end A162657.Eleven.Final

open A162657.Eleven

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R2_H2_R1.H3 := by
  intro q a b hq mem ha hb unit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact Bank.pay a b hq (by simpa using ha)
  · exact Wide.pair_45319 a b (by simpa using ha) unit
  · have hx : 27720 ∣ a+1 := by simpa using ha
    exact Arc.pair_1623931 a b (by omega) hb
  · exact Final.pair_55527473 a b (by simpa using ha) hb
