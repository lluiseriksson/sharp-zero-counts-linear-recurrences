import Init
namespace Quartic
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Law (f : Nat → Int) : Prop :=
  ∀ n, f (n+4) = 2*f (n+3) - 4*f (n+2) + 8*f (n+1) - 8*f n

structure V where
  a : Int
  b : Int
  c : Int
  d : Int

def row : Nat → V
  | 0 => ⟨1,0,0,0⟩
  | i+1 =>
    let w := row i
    ⟨-8*w.d, w.a+8*w.d, w.b-4*w.d, w.c+2*w.d⟩

def dot (w : V) (f : Nat → Int) (n : Nat) :=
  w.a*f n + w.b*f (n+1) + w.c*f (n+2) + w.d*f (n+3)

theorem shift (f : Nat → Int) (F : Law f) (j n : Nat) :
    f (n+j) = dot (row j) f n := by
  induction j generalizing n with
  | zero => simp [row, dot]
  | succ j ih =>
    rw [show n+j.succ = n+1+j by omega, ih]
    simp only [row, dot, Nat.add_assoc, F n, Int.add_mul, Int.sub_mul, Int.mul_sub,
      Int.mul_add, Int.mul_assoc, Int.neg_mul]
    rw [Int.mul_left_comm (row j).d 2, Int.mul_left_comm (row j).d 4,
        Int.mul_left_comm (row j).d 8, Int.mul_left_comm (row j).d 8]
    simp only [show 1+1 = (2 : Nat) from rfl, show 1+2 = (3 : Nat) from rfl]
    omega

def D : V :=
  ⟨-123800180305293456039280506157164323, 1724004816310391986035516359311360,
    118139965338870067301886751928221696, -64741451454856131993239626104963072⟩

theorem stride (f : Nat → Int) (F : Law f) (n : Nat) :
    f (n+138) - f n = 139 * dot D f n := by
  rw [shift f F 138 n]
  have e : row 138 = ⟨1+139*D.a,139*D.b,139*D.c,139*D.d⟩ := by
    apply V.mk.injEq _ _ _ _ _ _ _ _ |>.mpr
    decide +kernel
  rw [e]
  simp only [dot, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_assoc]
  omega

theorem period (f : Nat → Int) (F : Law f) (j n : Nat) :
    f (n+138*j) % 139 = f n % 139 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have := stride f F (n+138*j)
    omega

theorem scaledLaw (f g : Nat → Int) (F : Law f) (s : Nat) (A : Int)
    (ha : A ≠ 0) (E : ∀ n, f (n+s)-f n = A*g n) : Law g := by
  intro n
  apply Int.eq_of_mul_eq_mul_left ha
  simp only [Int.mul_add, Int.mul_sub]
  rw [Int.mul_left_comm A 2, Int.mul_left_comm A 4, Int.mul_left_comm A 8,
    Int.mul_left_comm A 8, ← E, ← E, ← E, ← E, ← E]
  rw [show n+4+s = n+s+4 by omega, show n+3+s = n+s+3 by omega,
      show n+2+s = n+s+2 by omega, show n+1+s = n+s+1 by omega, F n, F (n+s)]
  omega

def tri : Nat → Int
  | 0 => 0
  | j+1 => tri j + j

theorem taylor (f g : Nat → Int) (F : Law f) (s : Nat) (hs : 138 ∣ s)
    (A : Int) (ha : A ≠ 0) (E : ∀ n, f (n+s)-f n = A*g n) (n : Nat) :
    ∃ b : Int, ∀ j : Nat, ∃ z : Int,
    f (n+s*j)-f n = A*(j*g n + 139*(tri j*b) + 19321*z) := by
  have G := scaledLaw f g F s A ha E
  let h := fun i => (g (i+s)-g i)/139
  have H : ∀ i, g (i+s)-g i = 139*h i := by
    intro i
    apply Eq.symm
    apply Int.mul_ediv_cancel'
    apply Int.dvd_of_emod_eq_zero
    obtain ⟨k, hk⟩ := hs
    have := period g G k i
    rw [← hk] at this
    omega
  have L := scaledLaw g h G s 139 (by decide) H
  have U (j : Nat) : ∃ z : Int, g (n+s*j) = g n + 139*(j*h n) + 19321*z := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      have hh := H (n+s*j)
      have hd : 139 ∣ h (n+s*j)-h n := by
        obtain ⟨k, hk⟩ := hs
        have := period h L (k*j) n
        rw [← Nat.mul_assoc, ← hk] at this
        omega
      obtain ⟨w, hw⟩ := hd
      refine ⟨z+w, ?_⟩
      rw [Nat.mul_succ, ← Nat.add_assoc, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  refine ⟨h n, ?_⟩
  intro j
  induction j with
  | zero => exact ⟨0, by simp [tri]⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := U j
    refine ⟨z+w, ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, show f (n+s*j+s) = A*g (n+s*j)+f (n+s*j)
      from by have := E (n+s*j); omega, Int.add_sub_assoc, hz, ← Int.mul_add, hw,
      Int.natCast_succ, tri, Int.add_mul, Int.one_mul, Int.add_mul]
    exact congrArg (A * ·) (by omega)

theorem lift139 (f g : Nat → Int) (F : Law f) (s : Nat) (hs : 138 ∣ s)
    (A : Int) (ha : A ≠ 0) (E : ∀ n, f (n+s)-f n = A*g n) :
    ∃ G : Nat → Int, (∀ n, f (n+s*139)-f n = A*139*G n) ∧
      ∀ n, G n % 139 = g n % 139 := by
  let G := fun n => (f (n+s*139)-f n)/(A*139)
  have both (n : Nat) : f (n+s*139)-f n = A*139*G n ∧ G n % 139 = g n % 139 := by
    obtain ⟨b, hb⟩ := taylor f g F s hs A ha E n
    obtain ⟨z, hz⟩ := hb 139
    have e : f (n+s*139)-f n = A*139*(g n+139*(69*b+z)) := by
      rw [hz, Int.mul_assoc, show tri 139 = 9591 by decide +kernel]
      exact congrArg (A * ·) (by omega)
    have gg : G n = g n+139*(69*b+z) := Int.ediv_eq_of_eq_mul_right
      (Int.mul_ne_zero ha (by decide)) e
    rw [gg, e, Int.add_mul_emod_self_left]
    exact ⟨rfl,rfl⟩
  exact ⟨G, fun n => (both n).1, fun n => (both n).2⟩

theorem noReturn (f : Nat → Int) (F : Law f) (n j : Nat) (hj : 0 < j)
    (g : Nat → Int) (s : Nat) (hs : 138 ∣ s) (A : Int) (ha : A ≠ 0)
    (E : ∀ i, f (i+s)-f i = A*g i) (unit : ∃ t : Int, g n*t % 139 = 1) :
    f (n+s*j) ≠ f n := by
  induction j using Nat.strongRecOn generalizing g s A with
  | ind j ih =>
    intro he
    obtain ⟨b, hb⟩ := taylor f g F s hs A ha E n
    obtain ⟨z, hz⟩ := hb j
    rw [he, Int.sub_self] at hz
    have heq := (Int.mul_eq_zero.mp hz.symm).resolve_left ha
    have div : 139 ∣ j := by
      obtain ⟨t, ht⟩ := unit
      have h0 : (j : Int)*g n % 139 = 0 := by omega
      have h1 : (j : Int)*g n*t % 139 = 0 := by
        rw [Int.mul_emod, h0, Int.zero_mul]; rfl
      rw [Int.mul_assoc, Int.mul_emod, ht, Int.mul_one] at h1
      omega
    obtain ⟨k, hk⟩ := div
    obtain ⟨G, EG, mg⟩ := lift139 f g F s hs A ha E
    have ug : ∃ t : Int, G n*t % 139 = 1 := by
      obtain ⟨t, ht⟩ := unit
      refine ⟨t, ?_⟩
      rw [Int.mul_emod, mg, ← Int.mul_emod, ht]
    apply ih k (by omega) (by omega) G (s*139) (Nat.dvd_mul_right_of_dvd hs _)
      (A*139) (Int.mul_ne_zero ha (by decide)) EG ug
    rw [Nat.mul_assoc, ← hk, he]

def st : Nat → V
  | 0 => ⟨0,-9,-24,-44⟩
  | i+1 =>
    let w := st i
    ⟨w.b,w.c,w.d,2*w.d-4*w.c+8*w.b-8*w.a⟩

def u (i : Nat) := (st i).a
theorem recurrence : Law u := fun _ => rfl
def zeros : List Nat := [0,20,26,27,28,31,32,34,36,43,52]
def invs : List Int := [264,214,252,40,214,114,104,274,70,34,262]

def good (i : Nat) : Bool :=
  if u i % 139 == 0 then
    zeros.contains i && u i == 0 && invs.any (fun t => dot D u i*t % 139 == 1)
  else !(zeros.contains i)

theorem table : (List.range 138).all good = true := by decide +kernel

theorem exactZeros (n : Nat) : u n = 0 ↔ n ∈ zeros := by
  have check (i : Nat) (h : i < 138) := List.all_eq_true.mp table i (List.mem_range.mpr h)
  constructor
  · intro hn
    let r := n % 138
    let j := n / 138
    have de : r+138*j = n := Nat.mod_add_div n 138
    have hr := period u recurrence j r
    rw [de, hn] at hr
    have H := check r (by unfold r; omega)
    simp [good, show u r % 139 = 0 by omega] at H
    rcases H with ⟨⟨mem, eq⟩, t, _, ht⟩
    by_cases hj : j = 0
    · have : r = n := by omega
      rwa [← this]
    · exfalso
      apply noReturn u recurrence r j (by omega) (dot D u) 138 (by decide)
        139 (by decide) (stride u recurrence) ⟨t, ht⟩
      rw [de, hn, eq]
  · intro mem
    have bound : n < 138 := by simp [zeros] at mem; omega
    have H := check n bound
    by_cases h : u n % 139 = 0
    · simp [good, h, mem] at H
      exact H.1
    · simp [good, h, mem] at H

end Quartic
